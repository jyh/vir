#!/bin/bash
# run_935.sh — STATUS-vir row 935 (PREDICTIONS-CHAIN-LOGS-935): every output RESULTS-CHAIN-LOGS-935 scores, from brownfield/,
# each reader pinned at the 42 chains declared now (shim_929 too, ONCE, by its leading P). CL8 (the control, control/), CL9
# (run_932 as stored) and CL10 (regen_935) are run separately, BEFORE this.
# usage: bash object-NEXT887/row935/run_935.sh OUT     (OUT must not exist; then diff -r object-NEXT887/row935 OUT)
set -u
out=${1:?usage: run_935.sh OUT}
[ -e "$out" ] && { echo "run_935: $out exists" >&2; exit 2; }
mkdir -p "$out" || exit 2
d=object-NEXT887/row935
rc=0
python3 -I -B tools/chain_logs.py --chains 42 > "$out/chain-logs-935.out" 2>&1 || rc=1
python3 -I -B tools/chain_logs.py --selftest > "$out/chain-logs-selftest.out" 2>&1 || rc=1
python3 -I -B object-NEXT887/row928/census_928.py --selftest > "$out/census-selftest.out" 2>&1 || rc=1
python3 -I -B object-NEXT887/row928/census_928.py --chains 42 > "$out/census-935.out" 2>&1 || rc=1
python3 -I -B tools/chain_logs_at.py 42 --late --chains 42 > "$out/late-42.out" 2>&1 || rc=1
python3 -I -B object-NEXT887/row924/uncovered_924.py --chains 42 > "$out/uncovered-935.out" 2>&1 || rc=1
python3 -I -B tools/headline_rows.py --chains 42 > "$out/headline-rows.out" 2>&1 || rc=1
python3 -I -B object-NEXT887/row929/shim_929.py 42 > "$out/shim-935.out" 2>&1 || rc=1
python3 -I -B $d/score_935.py "$out" > "$out/score-935.out" 2>&1 || rc=1
python3 -I -B $d/plants_935.py "$out" "$out-plants" > "$out/plants-935.out" 2>&1 || rc=1
echo "run_935: rc $rc"
exit $rc
