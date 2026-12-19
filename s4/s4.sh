#!/bin/bash
# s4.sh NAME WORK: S4 for DEFLATE end to end; stops at the first failure. Logs logs/NAME-a.log and logs/NAME-b.log (never overwritten).
#   K7 = the built k7/ project of a checkout of this repository · XED = an Intel XED install (include/, lib/libxed.a)
#   ZINFLATE = ../deflate/x5/zinflate.c built against the pinned zlib 1.4 (deflate/DECLARATIONS-DEFLATE.md, Addendum A2)
set -euo pipefail
name=$1; work=$2; here=$(cd "$(dirname "$0")" && pwd); cd "$here"
: "${K7:?}" "${XED:?}" "${ZINFLATE:?}"
mkdir -p out "$work"
addr() { head -1 "$1" | cut -f2; }
: > "$work/empty.tsv"
./emit.sh "$name-a" "$work/empty.tsv" "$work/pass1.tsv"          # pass 1: the list of instruction texts
python3 asm.py table "$work/pass1.tsv" lengths.tsv               # their encoded lengths
./emit.sh "$name-b" "$here/lengths.tsv" "$here/out/listing.tsv"  # pass 2: the Program at those lengths
python3 asm.py image out/listing.tsv lengths.tsv out/deflate
cmp out/deflate.P.bin image/deflate.P.bin && cmp out/deflate.H.bin image/deflate.H.bin   # the committed image is this one
cc -O1 -Wall -I"$XED/include" decode.c "$XED/lib/libxed.a" -o "$work/decode"
grep '^P' out/listing.tsv > "$work/P.l"; grep '^H' out/listing.tsv > "$work/H.l"
"$work/decode" out/deflate.P.bin "$(addr "$work/P.l")" > out/P.dec
"$work/decode" out/deflate.H.bin "$(addr "$work/H.l")" > out/H.dec
python3 compare.py out/listing.tsv P out/P.dec
python3 compare.py out/listing.tsv H out/H.dec
cc -arch x86_64 -O1 -Wall run.c -o "$work/run86"
python3 ../deflate/corpus/gen_corpus.py --check ../deflate/corpus/data
python3 score.py "$work/run86" "$ZINFLATE" out/deflate.P.bin out/deflate.H.bin "$work/native" out/S4-RUN.tsv
cmp out/S4-RUN.tsv S4-RUN-1.tsv                                  # the committed table is this one
echo "S4-END $name"
