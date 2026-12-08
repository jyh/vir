#!/bin/bash
# run_937.sh — STATUS-vir row 937 (PREDICTIONS-CHAIN-LOGS-937): the outputs score_937 reads that a later regen can reproduce. Every
# chain reader at the 42 chains declared (the shim ONCE, by its leading P), the selftest and the backward mutant. NOT here, read
# from their stored files: red/ (the red-first selftest, the guard before and at the rule, the two guard plants), shapes-after.out
# (a census of every *.md page, which a new page moves by design), regen-937.out and guard-937.out.
# usage (from brownfield/): bash object-NEXT887/row937/run_937.sh OUT   (OUT must not exist; then diff -r object-NEXT887/row937 OUT)
set -u
out=${1:?usage: run_937.sh OUT}
[ -e "$out" ] && { echo "run_937: $out exists" >&2; exit 2; }
mkdir -p "$out" || exit 2
d=object-NEXT887/row937
rc=0
python3 -I -B tools/chain_logs.py --selftest > "$out/selftest.out" 2>&1 || rc=1
python3 -I -B $d/row937_mutants.py > "$out/mutants-937.out" 2>&1 || rc=1
python3 -I -B tools/chain_logs.py --chains 42 > "$out/chain-logs-937.out" 2>&1 || rc=1
python3 -I -B object-NEXT887/row928/census_928.py --selftest > "$out/census-selftest.out" 2>&1 || rc=1
python3 -I -B object-NEXT887/row928/census_928.py --chains 42 > "$out/census-937.out" 2>&1 || rc=1
python3 -I -B tools/chain_logs_at.py 42 --late --chains 42 > "$out/late-42.out" 2>&1 || rc=1
python3 -I -B object-NEXT887/row924/uncovered_924.py --chains 42 > "$out/uncovered-937.out" 2>&1 || rc=1
python3 -I -B tools/headline_rows.py --chains 42 > "$out/headline-rows.out" 2>&1 || rc=1
python3 -I -B object-NEXT887/row929/shim_929.py 42 > "$out/shim-937.out" 2>&1 || rc=1
python3 -I -B $d/score_937.py "$out" > "$out/score-937.out" 2>&1 || rc=1
python3 -I -B $d/plants_937.py "$out" "$out-plants" > "$out/plants-937.out" 2>&1 || rc=1
echo "run_937: rc $rc"
exit $rc
