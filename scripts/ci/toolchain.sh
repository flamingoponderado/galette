#!/usr/bin/env bash
# Provide the pinned OCaml/Rocq toolchain for CI on a self-hosted runner.
#
# The toolchain is an opam root of its own, kept outside the workspace in the
# runner's tool cache, so it is installed once and reused by later runs. It
# does not touch any opam root of the runner's user. The environment is
# exported to the following steps through $GITHUB_ENV and $GITHUB_PATH.
set -euo pipefail

OPAM_VERSION=2.6.1
OPAM_SHA256=b533d393a6967150d6ef41cb3d71e147e93ecbabeb59e921aa412c0ae79ebe3d
OCAML=ocaml-base-compiler.5.2.1
PACKAGES=(dune.3.24.2 rocq-core.9.3.0 rocq-stdlib.9.2.0 zarith.1.14)

# System packages cannot be installed here (no root): name what is missing.
missing=()
for tool in curl gcc make m4 patch unzip bzip2 git python3 pkg-config; do
  command -v "$tool" >/dev/null || missing+=("$tool")
done
if command -v gcc >/dev/null &&
   ! echo '#include <gmp.h>' | gcc -E -x c - >/dev/null 2>&1; then
  missing+=(libgmp-dev)
fi
if [ "${#missing[@]}" -ne 0 ]; then
  echo "::error::missing on this runner: ${missing[*]}. On Debian: apt install ${missing[*]}"
  exit 1
fi

key=$(printf '%s\n' "$OPAM_VERSION" "$OCAML" "${PACKAGES[@]}" | sha256sum | cut -c1-16)
dir="${RUNNER_TOOL_CACHE:?}/galette-toolchain-$key"
export OPAMROOT="$dir/root" OPAMSWITCH=galette OPAMYES=1 OPAMNOENVNOTICE=1 OPAMCOLOR=never
export PATH="$dir/bin:$PATH"

mkdir -p "$(dirname "$dir")"
exec 9>"$dir.lock"
flock 9

if [ -e "$dir/complete" ]; then
  echo "Reusing $dir"
else
  # Left over from an interrupted installation.
  rm -rf "$dir"
  mkdir -p "$dir/bin"
  curl --fail --location --silent --show-error --retry 3 --output "$dir/bin/opam" \
    "https://github.com/ocaml/opam/releases/download/$OPAM_VERSION/opam-$OPAM_VERSION-x86_64-linux"
  echo "$OPAM_SHA256  $dir/bin/opam" | sha256sum --check
  chmod +x "$dir/bin/opam"
  # Sandboxing needs unprivileged user namespaces, which a runner may forbid.
  opam init --bare --no-setup --disable-sandboxing default https://opam.ocaml.org
  opam switch create galette "$OCAML"
  opam install --no-depexts "${PACKAGES[@]}"
  opam clean --all-switches --download-cache --logs
  touch "$dir/complete"
fi

bin=$(opam var bin)
"$bin/rocq" --version
echo "dune $("$bin/dune" --version)"
if [ -n "${GITHUB_ENV:-}" ]; then
  {
    echo "OPAMROOT=$OPAMROOT"
    echo "OPAMSWITCH=$OPAMSWITCH"
    opam exec -- env | grep -E '^(OCAMLPATH|OCAMLFIND_[A-Z]+|OCAMLTOP_INCLUDE_PATH|CAML_LD_LIBRARY_PATH|OPAM_SWITCH_PREFIX|ROCQ[A-Z]*|COQ[A-Z]*)=' || true
  } >> "$GITHUB_ENV"
  printf '%s\n%s\n' "$dir/bin" "$bin" >> "$GITHUB_PATH"
fi
