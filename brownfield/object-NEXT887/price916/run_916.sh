#!/bin/bash
# STATUS-vir row 916 (PRICE-CJSON): regenerate every MEASURED figure of the page into OUT, then compare with this directory.
# usage (from brownfield/): bash object-NEXT887/price916/run_916.sh OUT     (OUT must not exist; no Lean is run)
# then: diff -r object-NEXT887/price916 OUT   (only run_916.sh itself differs: it is not regenerated)
set -u
out=${1:?usage: run_916.sh OUT}
[ -e "$out" ] && { echo "run_916: $out exists" >&2; exit 2; }
mkdir -p "$out" || exit 2
rc=0
python3 -I tools/weighted_planner.py --price cjson_j > "$out/weighted-cjson_j.out" 2>&1 || rc=1
for p in cjson_j dn_v2_j cares_whole_j; do
  python3 -I tools/back_edges.py "$p" > "$out/back-edges-$p.out" 2>&1 || rc=1
done
python3 -I tools/cjson_x86_census.py > "$out/x86-census-cjson_j.out" 2>&1 || rc=1
# 2026-12-08 (row 918): the tool now declares ten chains; `--chains 3` prints row 916's three, as chain-logs.out stores them.
python3 -I tools/chain_logs.py --chains 3 > "$out/chain-logs.out" 2>&1 || rc=1
python3 -I tools/row916_mutants.py > "$out/row916-mutants.out" 2>&1 || rc=1
echo "run_916: rc $rc"
exit $rc
