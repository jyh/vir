#!/bin/bash
# s4-deflate-cover.sh NAME WORK: what S4's streams ask of the compiled DEFLATE program (PREDICTIONS-S4-DEFLATE-COVER.md), end to end; exit 0 iff
# every step is ok and every table is the committed one. K7, SALTBUILD, ZINFLATE as in s4.sh. Logs logs/NAME-a.log and logs/NAME-b.log, never
# overwritten, and logs/NAME-steps.log. About three minutes, without the waits for the build lock.
set -euo pipefail
name=$1; work=$2; here=$(cd "$(dirname "$0")" && pwd); cd "$here"
: "${K7:?}" "${ZINFLATE:?}"
[ ! -e "logs/$name-steps.log" ] || { echo "REFUSED: logs/$name-steps.log exists"; exit 3; }
mkdir -p "$work"; work=$(cd "$work" && pwd)
python3 ../deflate/corpus/gen_corpus.py --check ../deflate/corpus/data
arch=(); [ "$(uname)" = Darwin ] && arch=(-arch x86_64)
cc "${arch[@]}" -O1 -Wall run.c -o "$work/run"; cc "${arch[@]}" -O1 -Wall cover.c -o "$work/cover"; cp "$ZINFLATE" "$work/zinflate"
./emit.sh "$name-a" "$here/lengths.tsv" "$work/listing.tsv"
python3 cover_deflate.py "$work" listing second > "$work/steps-0" || { cat "$work/steps-0"; exit 1; }      # second also writes jobs2.tsv, for Lean
S4_LEAN=CoverOracle.lean ./emit.sh "$name-b" "$work/jobs2.tsv" "$work/lean.tsv"
python3 cover_deflate.py "$work" listing second jumps > "$work/steps-1" || { cat "$work/steps-1"; exit 1; }
# each step in a directory of its own, two at a time
rc=0
for pair in "demand both" "first cells"; do
  pids=()
  for s in $pair; do
    mkdir -p "$work/$s"; cp "$work"/{run,cover,zinflate,listing.tsv} "$work/$s/"
    python3 cover_deflate.py "$work/$s" "$s" > "$work/steps-$s" 2>&1 & pids+=($!)
  done
  for p in "${pids[@]}"; do wait "$p" || rc=1; done
done
cat "$work/steps-1" "$work"/steps-{demand,first,both,cells} | tee "logs/$name-steps.log"
[ "$rc" = 0 ] && echo "S4-DEFLATE-COVER-END $name ok" | tee -a "logs/$name-steps.log"
exit "$rc"
