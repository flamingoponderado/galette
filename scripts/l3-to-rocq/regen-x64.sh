#!/bin/bash
# Regenerate theories/HOL/examples/l3_machine_code/x64/model/x64.v from
# HOL's x64Theory.  Needs a HOL4 build in which
# examples/l3-machine-code/x64/model has been built (Holmake), at the
# revision pinned by ../flapjack/HOL:
#
#   HOLDIR=/path/to/HOL scripts/l3-to-rocq/regen-x64.sh
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
ref=${FLAPJACK:-$root/../flapjack}
: "${HOLDIR:?set HOLDIR to a HOL4 build}"
export L3GEN=$here
export L3OUT=$(mktemp -d)
script=$ref/HOL/examples/l3-machine-code/x64/model/x64Script.sml
python3 "$here/l3-names.py" types "$script" > "$L3OUT/types.txt"
python3 "$here/l3-names.py" defs "$script" > "$L3OUT/defs.txt"
(cd "$HOLDIR/examples/l3-machine-code/x64/model" && "$HOLDIR/bin/hol" < "$here/x64.sml" > "$L3OUT/hol.log" 2>&1)
out=$root/theories/HOL/examples/l3_machine_code/x64/model/x64.v
cat "$here/x64-head.v" "$L3OUT/x64.v.body" > "$out"
python3 "$here/x64-patch.py" "$out"
if grep -q 'FAILED' "$out"; then grep 'FAILED' "$out"; exit 1; fi
echo "wrote $out"
