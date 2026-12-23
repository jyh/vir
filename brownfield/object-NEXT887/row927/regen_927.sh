#!/bin/bash
# regen_927.sh — STATUS-vir row 927 TL9: every older stored run regenerates after the tool change. Each run script writes into
# a fresh directory under SCRATCH; every file it writes is compared (cmp) with the stored file of the same name. From brownfield/.
# usage: bash object-NEXT887/row927/regen_927.sh SCRATCH > object-NEXT887/row927/regen-927.out   (SCRATCH must not exist)
set -u
s=${1:?usage: regen_927.sh SCRATCH}
[ -e "$s" ] && { echo "regen_927: SCRATCH exists" >&2; exit 2; }
mkdir -p "$s" || exit 2
rc=0
for pair in price916:run_916 row918:run_918 row920:run_920 row921:run_921 row922:run_922 row923:run_923 row924:run_924 \
            row925:run_925 row926:run_926; do
  dir=${pair%%:*}
  run=${pair##*:}
  o="$s/$dir"
  bash "object-NEXT887/$dir/$run.sh" "$o" > "$s/$run.stdout" 2>&1
  r=$?
  last=$(tail -n 1 "$s/$run.stdout")
  n=0; same=0; differ=0; extra=0
  for f in "$o"/*; do
    b=${f##*/}
    n=$((n + 1))
    if [ ! -f "object-NEXT887/$dir/$b" ] || [ -d "$f" ]; then
      extra=$((extra + 1)); echo "  EXTRA   $dir/$b"
    elif cmp -s "$f" "object-NEXT887/$dir/$b"; then
      same=$((same + 1))
    else
      differ=$((differ + 1)); echo "  DIFFERS $dir/$b"
    fi
  done
  echo "$run: rc=$r last=[$last] files=$n same=$same differ=$differ extra=$extra"
  { [ "$r" = 0 ] && [ "$differ" = 0 ] && [ "$extra" = 0 ] && [ "$last" = "$run: rc 0" ]; } || rc=1
done
if cmp -s "$s/price916/chain-logs.out" object-NEXT887/price917/chain-logs.out; then
  echo "price917/chain-logs.out: SAME as run_916's"
else
  echo "price917/chain-logs.out: DIFFERS from run_916's"; rc=1
fi
# (after the first run: TL9 as pinned read run_916 against price916, which holds row 916's outputs before row 917 gave the cJSON
# subject `--bool-not`; price917 holds row 917's re-run of the same script) every file run_916 writes, against price917
for f in "$s/price916"/*; do
  b=${f##*/}
  if cmp -s "$f" "object-NEXT887/price917/$b"; then echo "  vs price917: SAME    $b"; else echo "  vs price917: DIFFERS $b"; fi
done
echo "regen_927: rc $rc"
exit $rc
