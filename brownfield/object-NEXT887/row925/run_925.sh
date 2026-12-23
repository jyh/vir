#!/bin/bash
# STATUS-vir row 925 (CENSUS-CHAIN-FORMS-925): regenerate every figure of the census page into OUT, then compare with this
# directory. No Lean; tools/chain_logs.py is imported and never changed. Row 926: every forms_925/extra_925 call reads the first
# K=26 declared chains (`--chains 26`), the chains this census was written over, so later chains move nothing here.
# usage (from brownfield/): bash object-NEXT887/row925/run_925.sh OUT     (OUT must not exist)
# then: diff -r object-NEXT887/row925 OUT   (only the sources forms_925.py, extra_925.py, score_925.py, plants_925.py,
# run_925.sh and the two pin-time receipts selftest-pin.out, mutants-pin.out are only in the first)
set -u
out=${1:?usage: run_925.sh OUT}
[ -e "$out" ] && { echo "run_925: $out exists" >&2; exit 2; }
mkdir -p "$out" || exit 2
d=object-NEXT887/row925
K="--chains 26"
rc=0
python3 -I -B $d/forms_925.py $K > "$out/census-925.out" 2>&1 || rc=1
python3 -I -B $d/forms_925.py $K --selftest > "$out/selftest-925.out" 2>&1 || rc=1
{ python3 -I -B $d/forms_925.py $K --mutant M1; echo "M1 rc=$?"; python3 -I -B $d/forms_925.py $K --mutant M2; echo "M2 rc=$?"; } \
  > "$out/mutants-925.out" 2>&1
python3 -I -B $d/extra_925.py $K > "$out/extra-925.out" 2>&1 || rc=1
python3 -I -B tools/chain_logs.py --selftest > "$out/chain-logs-selftest.out" 2>&1 || rc=1
python3 -I -B $d/score_925.py "$out" > "$out/score-925.out" 2>&1 || rc=1
python3 -I -B $d/plants_925.py "$out" > "$out/plants-925.out" 2>&1 || rc=1
echo "run_925: rc $rc"
exit $rc
