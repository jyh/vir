#!/bin/bash
# run_932.sh — STATUS-vir row 932 (PREDICTIONS-CHAIN-LOGS-932): every output RESULTS-CHAIN-LOGS-932 scores, from brownfield/,
# each reader pinned at the 40 chains declared now (shim_929 too, ONCE, by its leading P). CL8 (the control, control/), CL9
# (run_931 as stored) and CL10 (regen_932) are run separately, BEFORE this.
# usage: bash object-NEXT887/row932/run_932.sh OUT     (OUT must not exist; then diff -r object-NEXT887/row932 OUT)
set -u
out=${1:?usage: run_932.sh OUT}
[ -e "$out" ] && { echo "run_932: $out exists" >&2; exit 2; }
mkdir -p "$out" || exit 2
d=object-NEXT887/row932
rc=0
python3 -I -B tools/chain_logs.py --chains 40 > "$out/chain-logs-932.out" 2>&1 || rc=1
python3 -I -B tools/chain_logs.py --selftest > "$out/chain-logs-selftest.out" 2>&1 || rc=1
python3 -I -B object-NEXT887/row928/census_928.py --selftest > "$out/census-selftest.out" 2>&1 || rc=1
python3 -I -B object-NEXT887/row928/census_928.py --chains 40 > "$out/census-932.out" 2>&1 || rc=1
python3 -I -B tools/chain_logs_at.py 40 --late --chains 40 > "$out/late-40.out" 2>&1 || rc=1
python3 -I -B object-NEXT887/row924/uncovered_924.py --chains 40 > "$out/uncovered-932.out" 2>&1 || rc=1
python3 -I -B tools/headline_rows.py --chains 40 > "$out/headline-rows.out" 2>&1 || rc=1
python3 -I -B object-NEXT887/row929/shim_929.py 40 > "$out/shim-932.out" 2>&1 || rc=1
python3 -I -B $d/score_932.py "$out" > "$out/score-932.out" 2>&1 || rc=1
python3 -I -B $d/plants_932.py "$out" "$out-plants" > "$out/plants-932.out" 2>&1 || rc=1
echo "run_932: rc $rc"
exit $rc
