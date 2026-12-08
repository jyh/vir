#!/bin/bash
# regen_935.sh — STATUS-vir row 935 CL10: every older stored run regenerates after chains 41-42 are declared. regen_935's
# fourteen runs (run_916 read against price917, row 927's TL9; run_929 with shim_929 pinned at 35; run_930 with both shim
# calls pinned at 37; run_931 every reader at 38), plus run_932 as stored (every reader at 40, the shim once at P = 40). Each run script writes into a fresh
# directory under SCRATCH; every file it writes is compared (cmp) with the stored file of the same name, and a differing file's
# diff is printed. From brownfield/.
# usage: bash object-NEXT887/row935/regen_935.sh SCRATCH > object-NEXT887/row935/regen-935.out   (SCRATCH must not exist)
set -u
s=${1:?usage: regen_935.sh SCRATCH}
[ -e "$s" ] && { echo "regen_935: SCRATCH exists" >&2; exit 2; }
mkdir -p "$s" || exit 2
rc=0
for triple in price916:run_916:price917 row918:run_918:row918 row920:run_920:row920 row921:run_921:row921 \
              row922:run_922:row922 row923:run_923:row923 row924:run_924:row924 row925:run_925:row925 \
              row926:run_926:row926 row927:run_927:row927 row928:run_928:row928 row929:run_929:row929 row930:run_930:row930 \
              row931:run_931:row931 row932:run_932:row932; do
  dir=${triple%%:*}
  rest=${triple#*:}
  run=${rest%%:*}
  ref=${rest##*:}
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
  { [ "$r" = 0 ] && [ "$extra" = 0 ] && [ "$last" = "$run: rc 0" ]; } || rc=1
done
echo "regen_935: rc $rc"
exit $rc
