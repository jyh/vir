#!/bin/bash
# STATUS-vir row 921 (RESULTS-CHAIN-LOGS-921): regenerate every MEASURED figure of the page into OUT, then compare with this
# directory.
# usage (from brownfield/): bash object-NEXT887/row921/run_921.sh OUT     (OUT must not exist; no Lean is run)
# then: diff -r object-NEXT887/row921 OUT   (only the three sources run_921.sh, score_921.py, plants_921.py and red/ differ:
# red/ holds the RED commit's diffs, c9b99b4d, before the scoping, and is not regenerated)
set -u
out=${1:?usage: run_921.sh OUT}
[ -e "$out" ] && { echo "run_921: $out exists" >&2; exit 2; }
mkdir -p "$out" || exit 2
rc=0
python3 -I tools/chain_logs.py --chains 16 > "$out/chain-logs-921.out" 2>&1 || rc=1
python3 -I tools/chain_logs.py --selftest > "$out/chain-logs-selftest.out" 2>&1 || rc=1
python3 -I tools/headline_rows.py --chains 16 > "$out/headline-rows.out" 2>&1 || rc=1
python3 -I tools/headline_rows.py --selftest > "$out/headline-rows-selftest.out" 2>&1 || rc=1
python3 -I tools/row920_mutants.py > "$out/row920-mutants.out" 2>&1 || rc=1
python3 -I object-NEXT887/row921/score_921.py "$out" > "$out/score-921.out" 2>&1 || rc=1
python3 -I object-NEXT887/row921/plants_921.py "$out" > "$out/plants-921.out" 2>&1 || rc=1
echo "run_921: rc $rc"
exit $rc
