#!/bin/bash
# STATUS-vir row 918 (RESULTS-CHAIN-LOGS-918): regenerate every MEASURED figure of the page into OUT, then compare with this
# directory.
# usage (from brownfield/): bash object-NEXT887/row918/run_918.sh OUT     (OUT must not exist; no Lean is run)
# then: diff -r object-NEXT887/row918 OUT   (only run_918.sh itself differs: it is not regenerated)
set -u
out=${1:?usage: run_918.sh OUT}
[ -e "$out" ] && { echo "run_918: $out exists" >&2; exit 2; }
mkdir -p "$out" || exit 2
rc=0
python3 -I tools/chain_logs.py --chains 10 > "$out/chain-logs-918.out" 2>&1 || rc=1
python3 -I tools/chain_logs.py --selftest > "$out/chain-logs-selftest.out" 2>&1 || rc=1
python3 -I tools/row918_mutants.py > "$out/row918-mutants.out" 2>&1 || rc=1
echo "run_918: rc $rc"
exit $rc
