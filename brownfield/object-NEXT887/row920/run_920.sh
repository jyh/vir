#!/bin/bash
# STATUS-vir row 920 part (a) (RESULTS-CHAIN-LOGS-920): regenerate every MEASURED figure of the page into OUT, then compare with
# this directory.
# usage (from brownfield/): bash object-NEXT887/row920/run_920.sh OUT     (OUT must not exist; no Lean is run)
# then: diff -r object-NEXT887/row920 OUT   (only run_920.sh and headline-rows-pre.out differ: the pre-change population was
# stored at the pin, 2e2f1ca6, and is not regenerated)
set -u
out=${1:?usage: run_920.sh OUT}
[ -e "$out" ] && { echo "run_920: $out exists" >&2; exit 2; }
mkdir -p "$out" || exit 2
rc=0
# 2026-12-08 (row 921): chain_logs now declares sixteen chains; `--chains 14` (both tools) reads row 920's fourteen, as the
# stored outputs were written.
python3 -I tools/chain_logs.py --chains 14 > "$out/chain-logs-920.out" 2>&1 || rc=1
python3 -I tools/chain_logs.py --selftest > "$out/chain-logs-selftest.out" 2>&1 || rc=1
python3 -I tools/headline_rows.py --chains 14 > "$out/headline-rows.out" 2>&1 || rc=1
python3 -I tools/headline_rows.py --selftest > "$out/headline-rows-selftest.out" 2>&1 || rc=1
python3 -I tools/row920_mutants.py > "$out/row920-mutants.out" 2>&1 || rc=1
echo "run_920: rc $rc"
exit $rc
