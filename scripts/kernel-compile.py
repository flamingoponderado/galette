#!/usr/bin/env python3
"""Run the Pancake compiler inside the Rocq kernel.

Writes a Rocq file that applies `checked_main.checked_main` (the definition the
extracted executable runs) to the given command-line arguments and Pancake
source, evaluates it with `vm_compute`, and prints the stdout and stderr
texts that the kernel computed. No extracted code is involved.

  scripts/kernel-compile.py --target=riscv prog.pnk > prog.S
  scripts/kernel-compile.py --target=arm8 prog.pnk
  scripts/kernel-compile.py --keep prog.v --target=riscv prog.pnk
                              # also keep the generated Rocq file

`--pancake` is added to the arguments. Requires a built `_build/default/theories`
(`dune build`). The exit code is 1 when the stderr text is an error message,
as for the executable.
"""
from __future__ import annotations

import argparse
import re
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
THEORIES = ROOT / "_build" / "default" / "theories"

TEMPLATE = """\
From Galette Require Import Base.
From Galette.HOL.src.string Require Import string.
From Galette.cakeml.misc Require Import misc.
From Galette.cakeml.basis.pure Require Import mlstring.
From Galette.cakeml.compiler.compiler Require checked_main.

Definition args : list mlstring := [{args}].

Definition src : string := {src}.

(** What the executable prints: the stdout chunks (concatenated) and the
    stderr text.  The latter is printed as byte values: an error message can
    quote one byte of a multi-byte character, which Rocq cannot print as a
    string. *)
Definition result : mlstring * list N :=
  let '(out, err) := checked_main.checked_main args src in
  (concat (append out), List.map Ascii.N_of_ascii (explode err)).

Set Printing Depth 1000000.
Eval vm_compute in result.
"""


def rocq_string(s: str) -> str:
    return s.replace('"', '""')


def rocq_source(data: bytes) -> str:
    """The source bytes as a Rocq term. Rocq files must be UTF-8 text, so
    anything else is written as a list of byte values."""
    try:
        text = data.decode("utf-8")
    except UnicodeDecodeError:
        text = "\0"
    if "\0" in text:
        return f"List.map Ascii.ascii_of_N [{'; '.join(map(str, data))}]%N"
    return f'"{rocq_string(text)}"%hstring'


def parse_output(text: str) -> tuple[bytes, bytes]:
    """Extract stdout and stderr from `= (strlit "...", [35; ...]) : ...`."""
    m = re.fullmatch(r'\s*= \(strlit\s+(?:EMPTYSTRING|"((?:[^"]|"")*)"),\s*\[([\d;\s]*)\](?:%N)?\)'
                     r'\s*: mlstring \* list N\s*', text)
    if m is None:
        sys.exit(f"unexpected Rocq output:\n{text[:2000]}")
    out = (m[1] or "").replace('""', '"').encode("utf-8")
    return out, bytes(int(b) for b in m[2].split(";") if b.strip())


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--keep", type=Path, help="write the generated Rocq file here")
    ap.add_argument("source", type=Path, help="Pancake source file")
    args, compiler_args = ap.parse_known_args()

    src = rocq_source(args.source.read_bytes())
    cl = ["--pancake"] + compiler_args
    v = TEMPLATE.format(args="; ".join(f'strlit "{rocq_string(a)}"%hstring' for a in cl),
                        src=src)
    with tempfile.TemporaryDirectory() as d:
        vfile = Path(d) / "KernelCompile.v"
        vfile.write_bytes(v.encode("utf-8"))
        if args.keep:
            args.keep.write_bytes(v.encode("utf-8"))
        r = subprocess.run(["rocq", "c", "-R", str(THEORIES), "Galette", str(vfile)],
                           capture_output=True)
    if r.returncode != 0:
        sys.stderr.buffer.write(r.stdout + r.stderr)
        return 2
    out, err = parse_output(r.stdout.decode("utf-8"))
    sys.stdout.buffer.write(out)
    sys.stderr.buffer.write(err)
    if err.startswith(b"###"):
        sys.stderr.buffer.write(b"Program exited with nonzero exit code.\n")
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
