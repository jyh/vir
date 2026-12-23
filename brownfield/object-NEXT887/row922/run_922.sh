#!/bin/bash
# STATUS-vir row 922 part (a) (RESULTS-CHAIN-LOGS-922): regenerate every MEASURED figure of the page into OUT, then compare with
# this directory.
# usage (from brownfield/): bash object-NEXT887/row922/run_922.sh OUT     (OUT must not exist; no Lean is run)
# then: diff -r object-NEXT887/row922 OUT   (only the three sources run_922.sh, score_922.py, plants_922.py differ)
set -u
out=${1:?usage: run_922.sh OUT}
[ -e "$out" ] && { echo "run_922: $out exists" >&2; exit 2; }
mkdir -p "$out" || exit 2
rc=0
python3 -I tools/chain_logs.py --chains 22 > "$out/chain-logs-922.out" 2>&1 || rc=1
python3 -I tools/chain_logs.py --selftest > "$out/chain-logs-selftest.out" 2>&1 || rc=1
python3 -I tools/headline_rows.py --chains 22 > "$out/headline-rows.out" 2>&1 || rc=1
python3 -I tools/headline_rows.py --selftest > "$out/headline-rows-selftest.out" 2>&1 || rc=1
python3 -I tools/row920_mutants.py > "$out/row920-mutants.out" 2>&1 || rc=1
python3 -I object-NEXT887/row922/score_922.py "$out" > "$out/score-922.out" 2>&1 || rc=1
python3 -I object-NEXT887/row922/plants_922.py "$out" > "$out/plants-922.out" 2>&1 || rc=1
echo "run_922: rc $rc"
exit $rc
