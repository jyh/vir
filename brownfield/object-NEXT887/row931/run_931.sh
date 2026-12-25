#!/bin/bash
# run_931.sh — STATUS-vir row 931 (PREDICTIONS-CHAIN-LOGS-931): every output RESULTS-CHAIN-LOGS-931 scores, from brownfield/,
# each reader pinned at the 38 chains declared now (shim_929 too, ONCE, by its leading P). CL8 (the red, red/) and CL10
# (regen_931) are run separately, BEFORE this.
# usage: bash object-NEXT887/row931/run_931.sh OUT     (OUT must not exist; then diff -r object-NEXT887/row931 OUT)
set -u
out=${1:?usage: run_931.sh OUT}
[ -e "$out" ] && { echo "run_931: $out exists" >&2; exit 2; }
mkdir -p "$out" || exit 2
d=object-NEXT887/row931
rc=0
python3 -I -B tools/chain_logs.py --chains 38 > "$out/chain-logs-931.out" 2>&1 || rc=1
python3 -I -B tools/chain_logs.py --selftest > "$out/chain-logs-selftest.out" 2>&1 || rc=1
python3 -I -B object-NEXT887/row928/census_928.py --selftest > "$out/census-selftest.out" 2>&1 || rc=1
python3 -I -B object-NEXT887/row928/census_928.py --chains 38 > "$out/census-931.out" 2>&1 || rc=1
python3 -I -B tools/chain_logs_at.py 38 --late --chains 38 > "$out/late-38.out" 2>&1 || rc=1
python3 -I -B object-NEXT887/row924/uncovered_924.py --chains 38 > "$out/uncovered-931.out" 2>&1 || rc=1
python3 -I -B tools/headline_rows.py --chains 38 > "$out/headline-rows.out" 2>&1 || rc=1
python3 -I -B object-NEXT887/row929/shim_929.py 38 > "$out/shim-931.out" 2>&1 || rc=1
python3 -I -B $d/score_931.py "$out" > "$out/score-931.out" 2>&1 || rc=1
python3 -I -B $d/plants_931.py "$out" "$out-plants" > "$out/plants-931.out" 2>&1 || rc=1
echo "run_931: rc $rc"
exit $rc
