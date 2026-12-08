#!/bin/bash
# run_929.sh — STATUS-vir row 929 (PREDICTIONS-CHAIN-LOGS-929): every output RESULTS-CHAIN-LOGS-929 scores, from brownfield/,
# each reader pinned at the 35 chains declared now. CL11 (the red) and CL12 (regen_929) are run separately, BEFORE this.
# usage: bash object-NEXT887/row929/run_929.sh OUT     (OUT must not exist; then diff -r object-NEXT887/row929 OUT)
set -u
out=${1:?usage: run_929.sh OUT}
[ -e "$out" ] && { echo "run_929: $out exists" >&2; exit 2; }
mkdir -p "$out" || exit 2
d=object-NEXT887/row929
rc=0
python3 -I -B tools/chain_logs.py --chains 35 > "$out/chain-logs-929.out" 2>&1 || rc=1
python3 -I -B tools/chain_logs.py --selftest > "$out/chain-logs-selftest.out" 2>&1 || rc=1
python3 -I -B object-NEXT887/row928/census_928.py --selftest > "$out/census-selftest.out" 2>&1 || rc=1
python3 -I -B object-NEXT887/row928/census_928.py --chains 35 > "$out/census-929.out" 2>&1 || rc=1
python3 -I -B tools/chain_logs_at.py 35 --late --chains 35 > "$out/late-35.out" 2>&1 || rc=1
python3 -I -B object-NEXT887/row924/uncovered_924.py --chains 35 > "$out/uncovered-929.out" 2>&1 || rc=1
python3 -I -B tools/headline_rows.py --chains 35 > "$out/headline-rows.out" 2>&1 || rc=1
python3 -I -B $d/shim_929.py 35 > "$out/shim-929.out" 2>&1 || rc=1   # row 930: pinned at 35 (it read len(CHAINS))
python3 -I -B $d/score_929.py "$out" > "$out/score-929.out" 2>&1 || rc=1
python3 -I -B $d/plants_929.py "$out" "$out-plants" > "$out/plants-929.out" 2>&1 || rc=1
echo "run_929: rc $rc"
exit $rc
