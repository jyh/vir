#!/bin/bash
# STATUS-vir row 924 (RESULTS-CHAIN-LOGS-924): regenerate every MEASURED figure of the page into OUT, then compare with this
# directory.
# usage (from brownfield/): bash object-NEXT887/row924/run_924.sh OUT     (OUT must not exist; no Lean is run)
# then: diff -r object-NEXT887/row924 OUT   (only the five sources run_924.sh, score_924.py, plants_924.py, row924_mutants.py,
# uncovered_924.py differ)
set -u
out=${1:?usage: run_924.sh OUT}
[ -e "$out" ] && { echo "run_924: $out exists" >&2; exit 2; }
mkdir -p "$out" || exit 2
rc=0
python3 -I tools/chain_logs.py --chains 26 > "$out/chain-logs-924.out" 2>&1 || rc=1
python3 -I tools/chain_logs.py --selftest > "$out/chain-logs-selftest.out" 2>&1 || rc=1
python3 -I tools/headline_rows.py --chains 26 > "$out/headline-rows.out" 2>&1 || rc=1
python3 -I tools/headline_rows.py --selftest > "$out/headline-rows-selftest.out" 2>&1 || rc=1
python3 -I tools/row920_mutants.py > "$out/row920-mutants.out" 2>&1 || rc=1
python3 -I -B object-NEXT887/row924/row924_mutants.py > "$out/row924-mutants.out" 2>&1 || rc=1
python3 -I -B object-NEXT887/row924/uncovered_924.py --chains 26 > "$out/uncovered-924.out" 2>&1 || rc=1
python3 -I object-NEXT887/row924/score_924.py "$out" > "$out/score-924.out" 2>&1 || rc=1
python3 -I object-NEXT887/row924/plants_924.py "$out" > "$out/plants-924.out" 2>&1 || rc=1
echo "run_924: rc $rc"
exit $rc
