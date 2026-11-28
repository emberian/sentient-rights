#!/bin/sh
# Regenerates every checked-in contract artifact from the Lean executable.
# Each file is rewritten from the parameters on its own `arena` line, so a
# clean tree must show no difference under `git diff -- contracts/` afterwards.
#
#   scripts/regen-contracts.sh                      rewrite contracts/*.contract
#   scripts/regen-contracts.sh transfer 4 0 8       add or rewrite one artifact
#
# The executable is $SENTIENT_RIGHTS_CONTRACT_EXE, or the one `lake build
# sentient-rights` leaves under lean/.lake.
set -eu
cd "$(dirname "$0")/.."
exe=${SENTIENT_RIGHTS_CONTRACT_EXE:-lean/.lake/build/bin/sentient-rights}
[ -x "$exe" ] || { echo "no Lean executable at $exe; run: cd lean && lake build sentient-rights" >&2; exit 1; }

emit() {
    out=contracts/$(echo "$*" | tr ' ' '-').contract
    "$exe" emit "$@" > "$out.tmp"
    mv "$out.tmp" "$out"
    echo "$out"
}

if [ "$#" -gt 0 ]; then
    emit "$@"
    exit 0
fi
for artifact in contracts/*.contract; do
    # "arena transfer d1=4 d2=0 R=3" becomes "transfer 4 0 3"
    emit $(sed -n '2{s/^arena //;s/[A-Za-z0-9]*=//g;p;}' "$artifact")
done
