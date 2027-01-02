#!/usr/bin/env python3
"""Byte-parity check of Galette's extracted compiler against the original.

Runs a compiler (by default Galette's extracted executable) as
`<compiler> --pancake --target=riscv < source.pnk` on every fixture of
Flapjack's small corpus (`../flapjack/scripts/parity-small-corpus.json`) and
compares the sha256 of stdout with the digest recorded from the original
CakeML executable (`cake`, sha256 recorded in
`../flapjack/scripts/guest-parity.json`).

With `--target=arm8` or `--target=x64` there are no recorded corpus digests:
every corpus fixture is compiled by both Galette and a live run of the oracle
(`--cake`) and stdout, stderr and the exit code are compared (galette's warning
about a program without `main`, which cake does not print, is allowed once at
the end of stderr); in addition, Flapjack's goldens for the target
(`../flapjack/scripts/<target>/parity/*.pnk`, the recorded output of
`cake --pancake --target=<target>` in `*.cake.S`) are compared with Galette's
stdout.

  scripts/parity.py                      # all fixtures
  scripts/parity.py -k ffi               # fixtures whose path contains "ffi"
  scripts/parity.py --compiler ~/pancake-lean/cakeml/developers/bin/cake
                                         # sanity-check the oracle itself
  scripts/parity.py --diff FIXTURE --cake PATH
                                         # show a diff against the oracle
  scripts/parity.py --vs-cake prog.pnk ...
                                         # compare the results with a
                                         # live run of the oracle (e.g. the
                                         # stateless-pancaketh guest programs)
  scripts/parity.py --target=arm8 --cake PATH
                                         # ARMv8 (or --target=x64): corpus
                                         # against the live oracle, plus
                                         # Flapjack's goldens
  scripts/parity.py --self-test          # test the comparison itself
  scripts/parity.py --kernel [prog.pnk ...]
                                         # compare the compiler run in the Rocq
                                         # kernel (scripts/kernel-compile.py)
                                         # with the extracted one: stdout,
                                         # stderr and exit code. Default: the
                                         # source-encoding fixtures in
                                         # scripts/kernel-fixtures and
                                         # Flapjack's ARMv8 programs

The oracle defaults to $CAKE, else ~/pancake-lean/cakeml/developers/bin/cake.
"""
from __future__ import annotations

import argparse
import difflib
import hashlib
import json
import os
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
REFERENCE = Path(os.environ.get("FLAPJACK", ROOT.parent / "flapjack")).resolve()
MANIFEST = REFERENCE / "scripts" / "parity-small-corpus.json"
DEFAULT_COMPILER = ROOT / "_build" / "default" / "extraction" / "galette.exe"
DEFAULT_CAKE = Path(os.environ.get(
    "CAKE", Path.home() / "pancake-lean" / "cakeml" / "developers" / "bin" / "cake"))
def goldens(target: str) -> list[Path]:
    return sorted((REFERENCE / "scripts" / target / "parity").glob("*.pnk"))

KERNEL_COMPILE = ROOT / "scripts" / "kernel-compile.py"
KERNEL_FIXTURES = ROOT / "scripts" / "kernel-fixtures"
TARGET = "riscv"


def compile_with(compiler: Path, source: Path, timeout: int) -> subprocess.CompletedProcess:
    with source.open("rb") as f:
        return subprocess.run([str(compiler), "--pancake", f"--target={TARGET}"], stdin=f,
                              capture_output=True, timeout=timeout)


# The warning that only galette prints (checked_main.v), for a program without
# a main function. No other difference from cake's stderr is accepted.
NO_MAIN_WARNING = (
    b"# WARNING:\n"
    b"the compiler correctness theorem does not cover this program: "
    b"it has no main function (the compiler adds one that returns 0)\n\n")


def same_result(ours: subprocess.CompletedProcess, theirs: subprocess.CompletedProcess) -> bool:
    """Equal stdout, stderr and exit code, except that after a successful
    compilation one NO_MAIN_WARNING may follow cake's stderr."""
    if (ours.stdout, ours.returncode) != (theirs.stdout, theirs.returncode):
        return False
    return ours.stderr == theirs.stderr or (
        ours.returncode == 0 and ours.stderr == theirs.stderr + NO_MAIN_WARNING)


def self_test() -> int:
    def result(stderr: bytes, code: int = 0, stdout: bytes = b"asm"):
        return subprocess.CompletedProcess([], code, stdout, stderr)

    own, cake = NO_MAIN_WARNING, b"# WARNING:\nx is redeclared\n\n"
    other = own.replace(b"it has no main function (the compiler adds one that returns 0)",
                        b"it declares too many exceptions")
    assert other != own
    cases = [  # ours, theirs, expected
        (result(b""), result(b""), True),
        (result(own), result(b""), True),
        (result(cake), result(cake), True),
        (result(cake + own), result(cake), True),
        (result(own), result(cake), False),           # cake's warning is lost
        (result(b""), result(cake), False),
        (result(own + cake), result(cake), False),    # not at the end
        (result(own + own), result(b""), False),      # printed twice
        (result(other), result(b""), False),          # another reason
        (result(own + other), result(b""), False),
        (result(own + b"extra\n"), result(b""), False),
        (result(b"extra\n" + own), result(b""), False),
        (result(own[:-1]), result(b""), False),
        (result(own, 1), result(b"", 1), False),      # only on success
        (result(own, 0), result(b"", 1), False),
        (result(own, stdout=b"other"), result(b""), False),
    ]
    bad = [i for i, (ours, theirs, want) in enumerate(cases) if same_result(ours, theirs) != want]
    print(f"self-test FAILED: cases {bad}" if bad else "self-test OK")
    return 1 if bad else 0


def same_as_cake(compiler: Path, cake: Path, src: Path, timeout: int) -> str:
    try:
        ours = compile_with(compiler, src, timeout)
        theirs = compile_with(cake, src, timeout)
    except subprocess.TimeoutExpired:
        return "TIMEOUT"
    if same_result(ours, theirs):
        return "ok"
    return f"MISMATCH (exit {ours.returncode} vs {theirs.returncode})"


def kernel_parity(args) -> int:
    def check(src: Path) -> str:
        try:
            ours = subprocess.run([sys.executable, str(KERNEL_COMPILE), f"--target={TARGET}", str(src)],
                                  capture_output=True, timeout=args.timeout)
            theirs = compile_with(args.compiler, src, args.timeout)
        except subprocess.TimeoutExpired:
            return "TIMEOUT"
        if (ours.stdout, ours.stderr, ours.returncode) == (theirs.stdout, theirs.stderr, theirs.returncode):
            return "ok"
        return f"MISMATCH (exit {ours.returncode} vs {theirs.returncode})"

    sources = args.kernel or [*sorted(KERNEL_FIXTURES.glob("*.pnk")), *goldens("arm8")]
    sources = [s for s in sources if args.filter in str(s)]
    bad = 0
    with ThreadPoolExecutor(min(8, os.cpu_count() or 1)) as pool:
        for src, status in zip(sources, pool.map(check, sources)):
            bad += status != "ok"
            print(f"{status:24} {src}")
    print(f"{len(sources) - bad} identical, {bad} different")
    return 0 if sources and bad == 0 else 1


def oracle_parity(args) -> int:
    ok = bad = 0
    fixtures = json.loads(MANIFEST.read_text())["fixtures"]
    for f in fixtures:
        if args.filter not in f["path"]:
            continue
        status = same_as_cake(args.compiler, args.cake, REFERENCE / f["path"], args.timeout)
        ok += status == "ok"
        bad += status != "ok"
        print(f"{status:24} {f['path']}")
    for src in goldens(args.target):
        if args.filter not in str(src):
            continue
        golden = src.with_suffix(".cake.S").read_bytes()
        try:
            r = compile_with(args.compiler, src, args.timeout)
            status = "ok" if r.stdout == golden else f"MISMATCH (exit {r.returncode})"
        except subprocess.TimeoutExpired:
            status = "TIMEOUT"
        ok += status == "ok"
        bad += status != "ok"
        print(f"{status:24} {src.relative_to(REFERENCE)} (golden)")
    print(f"{ok} identical, {bad} different")
    return 0 if bad == 0 else 1


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--compiler", type=Path, default=DEFAULT_COMPILER)
    ap.add_argument("-k", dest="filter", default="")
    ap.add_argument("--timeout", type=int, default=600)
    ap.add_argument("--diff", metavar="FIXTURE", help="diff one fixture against --cake output")
    ap.add_argument("--cake", type=Path, default=DEFAULT_CAKE)
    ap.add_argument("--vs-cake", nargs="+", type=Path, metavar="PNK")
    ap.add_argument("--target", choices=["riscv", "arm8", "x64"], default="riscv")
    ap.add_argument("--kernel", nargs="*", type=Path, metavar="PNK",
                    help="compare the compiler run in the Rocq kernel with --compiler")
    ap.add_argument("--self-test", action="store_true", help="test the comparison with cake")
    args = ap.parse_args()
    if args.self_test:
        return self_test()
    global TARGET
    TARGET = args.target

    if args.kernel is not None:
        return kernel_parity(args)

    if args.vs_cake:
        bad = 0
        for src in args.vs_cake:
            ours = compile_with(args.compiler, src, args.timeout)
            theirs = compile_with(args.cake, src, args.timeout)
            same = same_result(ours, theirs)
            bad += not same
            print(f"{'ok' if same else 'MISMATCH':10} {hashlib.sha256(ours.stdout).hexdigest()[:16]} "
                  f"{len(ours.stdout)} bytes  {src}")
        return 1 if bad else 0

    if args.target != "riscv" and not args.diff:
        return oracle_parity(args)

    fixtures = json.loads(MANIFEST.read_text())["fixtures"]
    if args.diff:
        f = next(x for x in fixtures if args.diff in x["path"])
        src = REFERENCE / f["path"]
        ours = compile_with(args.compiler, src, args.timeout).stdout.decode(errors="replace")
        theirs = compile_with(args.cake, src, args.timeout).stdout.decode(errors="replace")
        sys.stdout.writelines(difflib.unified_diff(theirs.splitlines(True), ours.splitlines(True),
                                                   "cake", "galette", n=2))
        return 0

    ok = bad = 0
    for f in fixtures:
        if args.filter not in f["path"]:
            continue
        src = REFERENCE / f["path"]
        try:
            r = compile_with(args.compiler, src, args.timeout)
            digest = hashlib.sha256(r.stdout).hexdigest()
            status = "ok" if digest == f["cake_sha256"] else f"MISMATCH (exit {r.returncode})"
        except subprocess.TimeoutExpired:
            status = "TIMEOUT"
        if status == "ok":
            ok += 1
        else:
            bad += 1
        print(f"{status:24} {f['path']}")
    print(f"{ok} identical, {bad} different")
    return 0 if bad == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
