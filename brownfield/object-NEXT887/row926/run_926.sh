#!/bin/bash
# STATUS-vir row 926 (RESULTS-CHAIN-LOGS-926): regenerate every MEASURED figure of the page into OUT, then compare with this
# directory. Every reader is pinned at K=31 (`--chains 31`), the chains declared when this was written.
# usage (from brownfield/): bash object-NEXT887/row926/run_926.sh OUT     (OUT must not exist; no Lean is run)
# then: diff -r object-NEXT887/row926 OUT   (only the sources run_926.sh, score_926.py, plants_926.py and the red receipts
# red/ are only in the first)
set -u
out=${1:?usage: run_926.sh OUT}
[ -e "$out" ] && { echo "run_926: $out exists" >&2; exit 2; }
mkdir -p "$out" || exit 2
d=object-NEXT887/row926
rc=0
python3 -I -B tools/chain_logs.py --chains 31 > "$out/chain-logs-926.out" 2>&1 || rc=1
python3 -I -B tools/chain_logs.py --selftest > "$out/chain-logs-selftest.out" 2>&1 || rc=1
python3 -I -B tools/headline_rows.py --chains 31 > "$out/headline-rows.out" 2>&1 || rc=1
python3 -I -B tools/headline_rows.py --selftest > "$out/headline-rows-selftest.out" 2>&1 || rc=1
python3 -I -B object-NEXT887/row924/uncovered_924.py --chains 31 > "$out/uncovered-926.out" 2>&1 || rc=1
python3 -I -B object-NEXT887/row925/forms_925.py --chains 26 --selftest > "$out/forms-925-selftest.out" 2>&1 || rc=1
python3 -I -B $d/score_926.py "$out" > "$out/score-926.out" 2>&1 || rc=1
python3 -I -B $d/plants_926.py "$out" > "$out/plants-926.out" 2>&1 || rc=1
echo "run_926: rc $rc"
exit $rc
