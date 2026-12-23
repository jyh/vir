#!/bin/bash
# run_927.sh — STATUS-vir row 927 (PREDICTIONS-CHAIN-LOGS-927): every output RESULTS-CHAIN-LOGS-927 scores, from brownfield/.
# usage: bash object-NEXT887/row927/run_927.sh OUT     (OUT must not exist; then diff -r object-NEXT887/row927 OUT)
# TL9 (every older stored run regenerates) is regen_927.sh's, run separately: it reruns nine run scripts.
set -u
out=${1:?usage: run_927.sh OUT}
[ -e "$out" ] && { echo "run_927: $out exists" >&2; exit 2; }
mkdir -p "$out" || exit 2
d=object-NEXT887/row927
rc=0
python3 -I -B tools/chain_logs.py --selftest > "$out/chain-logs-selftest.out" 2>&1 || rc=1
for k in 26 31; do
  python3 -I -B tools/chain_logs.py --chains $k > "$out/default-$k.out" 2>&1 || rc=1
  for t in next add next,add; do
    python3 -I -B tools/chain_logs.py --chains $k --tiers $t > "$out/tiers-$t-$k.out" 2>&1 || rc=1
  done
done
python3 -I -B tools/chain_logs.py --tiers next,add --chains 26 > "$out/tiers-swapped-26.out" 2>&1 || rc=1
{ for a in "--tiers slash" "--tiers comma" "--tiers next,next" "--tiers" "--tier next"; do
    python3 -I -B tools/chain_logs.py $a; echo "[$a] rc=$?"
  done
  python3 -I -B tools/chain_logs.py --help > "$out/help.out" 2>&1; echo "[--help] rc=$?"; } > "$out/refusals.out" 2>&1
python3 -I -B $d/row927_mutants.py > "$out/mutants-927.out" 2>&1 || rc=1
python3 -I -B $d/score_927.py "$out" > "$out/score-927.out" 2>&1 || rc=1
python3 -I -B $d/plants_927.py "$out" > "$out/plants-927.out" 2>&1 || rc=1
echo "run_927: rc $rc"
exit $rc
