#!/bin/bash
# s4-router.sh NAME WORK: S4 for the router end to end (PREDICTIONS-S4-ROUTER.md); stops at the first failure. Logs logs/NAME-*.log
# (never overwritten). K7 = the built k7/ project of a checkout of this repository · XED = an Intel XED install
set -euo pipefail
name=$1; work=$2; here=$(cd "$(dirname "$0")" && pwd); cd "$here"
: "${K7:?}" "${XED:?}"
mkdir -p out "$work"
addr() { awk -F'\t' '$1 == "P" { print $2; exit }' "$1"; }
python3 router_worlds.py out/worlds.tsv
: > "$work/empty.tsv"
S4_PROG=router ./emit.sh "$name-a" "$work/empty.tsv" "$work/pass1.tsv"                    # pass 1: the instruction texts
python3 asm.py table "$work/pass1.tsv" lengths-router.tsv                                 # their encoded lengths
S4_PROG=router ./emit.sh "$name-b" "$here/lengths-router.tsv" "$here/out/router.tsv"      # pass 2: the Program at those lengths
S4_PROG=routeru ./emit.sh "$name-u" "$here/lengths-router.tsv" "$here/out/routeru.tsv"    # the unchecked Program
S4_LEAN=RouterOracle.lean S4_WORLDS="$here/out/worlds.tsv" S4_REGION=35192962023424 \
  ./emit.sh "$name-o" "$here/lengths-router.tsv" "$here/S4-ROUTER-EXPECTED.tsv"           # the Lean source run on every world
cc -O1 -Wall -I"$XED/include" decode.c "$XED/lib/libxed.a" -o "$work/decode"
for p in router routeru; do
  python3 asm.py image "out/$p.tsv" lengths-router.tsv "out/$p"
  if [ -e "image/$p.P.bin" ]; then cmp "out/$p.P.bin" "image/$p.P.bin"; fi                 # the committed image is this one
  "$work/decode" "out/$p.P.bin" "$(addr "out/$p.tsv")" > "out/$p.dec"
  python3 compare.py "out/$p.tsv" P "out/$p.dec"
done
cc -arch x86_64 -O1 -Wall run_router.c -o "$work/run86"
python3 score_router.py "$work/run86" out/router.P.bin out/worlds.tsv S4-ROUTER-EXPECTED.tsv S4-ROUTER-RUN.tsv
python3 score_router.py --res "$work/run86" out/router.P.bin out/worlds.tsv S4-ROUTER-RES.tsv
python3 score_router.py "$work/run86" out/routeru.P.bin out/worlds.tsv S4-ROUTER-EXPECTED.tsv S4-ROUTERU-RUN.tsv --r4
find . -maxdepth 1 -name 'S4-ROUTER*.worlds' -delete
echo "S4-ROUTER-END $name"
