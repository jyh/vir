#!/bin/bash
# STATUS-vir row 923 part (b1) (RESULTS-CHAIN-LOGS-923): regenerate every MEASURED figure of the page into OUT, then compare with
# this directory.
# usage (from brownfield/): bash object-NEXT887/row923/run_923.sh OUT     (OUT must not exist; no Lean is run)
# then: diff -r object-NEXT887/row923 OUT   (only the three sources run_923.sh, score_923.py, plants_923.py differ)
set -u
out=${1:?usage: run_923.sh OUT}
[ -e "$out" ] && { echo "run_923: $out exists" >&2; exit 2; }
mkdir -p "$out" || exit 2
rc=0
python3 -I tools/chain_logs.py --chains 23 > "$out/chain-logs-923.out" 2>&1 || rc=1
python3 -I tools/chain_logs.py --selftest > "$out/chain-logs-selftest.out" 2>&1 || rc=1
python3 -I tools/headline_rows.py --chains 23 > "$out/headline-rows.out" 2>&1 || rc=1
python3 -I tools/headline_rows.py --selftest > "$out/headline-rows-selftest.out" 2>&1 || rc=1
python3 -I tools/row920_mutants.py > "$out/row920-mutants.out" 2>&1 || rc=1
python3 -I object-NEXT887/row923/score_923.py "$out" > "$out/score-923.out" 2>&1 || rc=1
python3 -I object-NEXT887/row923/plants_923.py "$out" > "$out/plants-923.out" 2>&1 || rc=1
echo "run_923: rc $rc"
exit $rc
