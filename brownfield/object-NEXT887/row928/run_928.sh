#!/bin/bash
# run_928.sh — STATUS-vir row 928 (PREDICTIONS-CHAIN-LOGS-928): every output RESULTS-CHAIN-LOGS-928 scores, from brownfield/.
# usage: bash object-NEXT887/row928/run_928.sh OUT     (OUT must not exist; then diff -r object-NEXT887/row928 OUT)
# LT8 (every older stored run regenerates) is regen_928.sh's, run separately and BEFORE this: score_928 reads regen-928.out.
set -u
out=${1:?usage: run_928.sh OUT}
[ -e "$out" ] && { echo "run_928: $out exists" >&2; exit 2; }
mkdir -p "$out" || exit 2
d=object-NEXT887/row928
rc=0
python3 -I -B $d/census_928.py --selftest > "$out/census-selftest.out" 2>&1 || rc=1
# row 929 (PREDICTIONS-CHAIN-LOGS-929): the census and the three --late reports are pinned at the 31 chains declared when
# they were written (census_928 --chains 31; tools/chain_logs_at.py 31), since chains 32-35 cover numbers they cite.
python3 -I -B $d/census_928.py --chains 31 > "$out/census-928.out" 2>&1 || rc=1
python3 -I -B tools/chain_logs.py --selftest > "$out/chain-logs-selftest.out" 2>&1 || rc=1
for k in 26 31; do
  python3 -I -B tools/chain_logs_at.py 31 --late --chains $k > "$out/late-$k.out" 2>&1 || rc=1
done
python3 -I -B tools/chain_logs_at.py 31 --late --tiers next,add --chains 31 > "$out/late-tiers-31.out" 2>&1 || rc=1
{ for a in "--late --late" "--late 26"; do
    python3 -I -B tools/chain_logs.py $a; echo "[$a] rc=$?"
  done; } > "$out/refusals-928.out" 2>&1
python3 -I -B $d/row928_mutants.py > "$out/mutants-928.out" 2>&1 || rc=1
python3 -I -B $d/score_928.py "$out" > "$out/score-928.out" 2>&1 || rc=1
python3 -I -B $d/plants_928.py "$out" > "$out/plants-928.out" 2>&1 || rc=1
echo "run_928: rc $rc"
exit $rc
