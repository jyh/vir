#!/bin/bash
# run_930.sh — STATUS-vir row 930 (PREDICTIONS-CHAIN-LOGS-930): every output RESULTS-CHAIN-LOGS-930 scores, from brownfield/,
# each reader pinned at the 37 chains declared now (shim_929 too, by its leading P). CL9 (the red, red/) and CL11
# (regen_930) are run separately, BEFORE this.
# usage: bash object-NEXT887/row930/run_930.sh OUT     (OUT must not exist; then diff -r object-NEXT887/row930 OUT)
set -u
out=${1:?usage: run_930.sh OUT}
[ -e "$out" ] && { echo "run_930: $out exists" >&2; exit 2; }
mkdir -p "$out" || exit 2
d=object-NEXT887/row930
rc=0
python3 -I -B tools/chain_logs.py --chains 37 > "$out/chain-logs-930.out" 2>&1 || rc=1
python3 -I -B tools/chain_logs.py --selftest > "$out/chain-logs-selftest.out" 2>&1 || rc=1
python3 -I -B object-NEXT887/row928/census_928.py --selftest > "$out/census-selftest.out" 2>&1 || rc=1
python3 -I -B object-NEXT887/row928/census_928.py --chains 37 > "$out/census-930.out" 2>&1 || rc=1
python3 -I -B tools/chain_logs_at.py 37 --late --chains 37 > "$out/late-37.out" 2>&1 || rc=1
python3 -I -B object-NEXT887/row924/uncovered_924.py --chains 37 > "$out/uncovered-930.out" 2>&1 || rc=1
python3 -I -B tools/headline_rows.py --chains 37 > "$out/headline-rows.out" 2>&1 || rc=1
python3 -I -B object-NEXT887/row929/shim_929.py 37 > "$out/shim-930.out" 2>&1 || rc=1
python3 -I -B object-NEXT887/row929/shim_929.py 37 > "$out/shim-930-unpinned.out" 2>&1 || rc=1   # row 931: pinned at 37 (unpinned it read len(CHAINS); at 37 declared it was the unpinned reading)
python3 -I -B $d/score_930.py "$out" > "$out/score-930.out" 2>&1 || rc=1
python3 -I -B $d/plants_930.py "$out" "$out-plants" > "$out/plants-930.out" 2>&1 || rc=1
echo "run_930: rc $rc"
exit $rc
