#!/bin/bash
# regen_937.sh — STATUS-vir row 937 PH10: every older stored run regenerates after the placeholder rule. regen_935's fifteen runs
# (regen_935.sh, verbatim), then run_935 as stored (every reader at 42, row 935's CL1-CL13), which NO earlier regen ran: that is
# why chain_guard's --regen could not see a move at K = 42 (PH13). Each run's DECLARED rc is the fourth field: run_935 is 1, because
# the rule makes CL12 HOLD where row 935 RECORDED FALSE (PH8: census-935, late-42, score-935 and plants-935 differ, and are printed).
# Each run script writes into a fresh directory under SCRATCH; every file it writes is compared (cmp) with the stored file of the
# same name, and a differing file's diff is printed. From brownfield/.
# usage: bash object-NEXT887/row937/regen_937.sh SCRATCH > object-NEXT887/row937/regen-937.out   (SCRATCH must not exist)
set -u
s=${1:?usage: regen_937.sh SCRATCH}
[ -e "$s" ] && { echo "regen_937: SCRATCH exists" >&2; exit 2; }
mkdir -p "$s" || exit 2
rc=0
for quad in price916:run_916:price917:0 row918:run_918:row918:0 row920:run_920:row920:0 row921:run_921:row921:0 \
            row922:run_922:row922:0 row923:run_923:row923:0 row924:run_924:row924:0 row925:run_925:row925:0 \
            row926:run_926:row926:0 row927:run_927:row927:0 row928:run_928:row928:0 row929:run_929:row929:0 row930:run_930:row930:0 \
            row931:run_931:row931:0 row932:run_932:row932:0 row935:run_935:row935:1; do
  dir=${quad%%:*}
  rest=${quad#*:}
  run=${rest%%:*}
  rest=${rest#*:}
  ref=${rest%%:*}
  want=${rest##*:}
  o="$s/$dir"
  bash "object-NEXT887/$dir/$run.sh" "$o" > "$s/$run.stdout" 2>&1
  r=$?
  last=$(tail -n 1 "$s/$run.stdout")
  n=0; same=0; differ=0; extra=0
  for f in "$o"/*; do
    b=${f##*/}
    n=$((n + 1))
    if [ ! -f "object-NEXT887/$ref/$b" ] || [ -d "$f" ]; then
      extra=$((extra + 1)); echo "  EXTRA   $ref/$b"
    elif cmp -s "$f" "object-NEXT887/$ref/$b"; then
      same=$((same + 1))
    else
      differ=$((differ + 1)); echo "  DIFFERS $ref/$b"
      diff "object-NEXT887/$ref/$b" "$f" | sed 's/^/    /'
    fi
  done
  echo "$run (against $ref): rc=$r last=[$last] files=$n same=$same differ=$differ extra=$extra"
  { [ "$r" = "$want" ] && [ "$extra" = 0 ] && [ "$last" = "$run: rc $want" ]; } || rc=1
done
echo "regen_937: rc $rc"
exit $rc
