#!/bin/bash
# s4-crc-fn.sh NAME WORK: the one program of `crc32_x86_fn`, as bytes, run on every input with nothing patched (PREDICTIONS-PARAMS.md, PA6, PA7, PB4). Stops at the first failure.
# The road is s4-crc-fast.sh's. XED = an Intel XED install · SALTBUILD = the build wrapper. Log logs/NAME.log, never overwritten.
set -euo pipefail
name=$1; work=$2; here=$(cd "$(dirname "$0")" && pwd); cd "$here"
: "${XED:?}" "${SALTBUILD:?}"
[ -e "logs/$name.log" ] && { echo "REFUSED: logs/$name.log exists"; exit 3; }
mkdir -p "$work" logs; work=$(cd "$work" && pwd)
python3 -B crc_test.py pairs "$work/pairs.tsv"
python3 -B crc_fn.py printer EmitCrc.lean "$work/EmitCrcFn.lean"
lean() {   # lean TABLE: one run of the printer
  rc=0; (cd .. && S4_TABLE="$1" S4_OUT="$work/crc.tsv" S4_PAIRS="$work/pairs.tsv" S4_DIFF="$work/crc.diff" "$SALTBUILD" "$work/EmitCrcFn.lean") > "$work/full.log" 2>&1 || rc=$?
  [ "$rc" = 0 ] || { grep -E 'error|EXIT' "$work/full.log" | head -5; exit 1; }
}
if [ ! -e lengths-crc-fn.tsv ]; then   # the first time: a pass with no lengths, to learn the texts
  : > "$work/none.tsv"; lean "$work/none.tsv"; python3 asm.py table "$work/crc.tsv" lengths-crc-fn.tsv
fi
lean "$here/lengths-crc-fn.tsv"
{ echo "s4-crc-fn.sh: EmitCrc.lean sha256 $(shasum -a 256 < EmitCrc.lean | cut -c1-16) full log $(wc -c < "$work/full.log" | tr -d ' ') bytes sha256 $(shasum -a 256 < "$work/full.log" | cut -c1-16)"
  grep -E '^S4-|saltbuild (COUNTS|EXIT)' "$work/full.log"; } > "logs/$name.log"
{
  grep -q 'most-differences 0$' "$work/full.log" && echo 'the program is the same for every pair'
  python3 asm.py table "$work/crc.tsv" "$work/lengths.tsv" && cmp "$work/lengths.tsv" lengths-crc-fn.tsv
  python3 asm.py image "$work/crc.tsv" lengths-crc-fn.tsv "$work/crc"
  [ -e image/crc32_z_fn.P.bin ] || { cp "$work/crc.P.bin" image/crc32_z_fn.P.bin; echo 'the image is new'; }
  cmp "$work/crc.P.bin" image/crc32_z_fn.P.bin
  echo 'the committed image is this one'
  cc -O1 -Wall -I"$XED/include" decode.c "$XED/lib/libxed.a" -o "$work/decode"
  "$work/decode" image/crc32_z_fn.P.bin 35184372088832 2>/dev/null > "$work/crc.dec"
  python3 compare.py "$work/crc.tsv" P "$work/crc.dec" > "$work/cb1.txt" || { echo "NOT EQUAL $(head -2 "$work/cb1.txt" | tr '\n' ' ')"; exit 1; }
  echo "XED $(head -1 "$work/cb1.txt")"
  echo "image sha256 $(shasum -a 256 < image/crc32_z_fn.P.bin | cut -c1-16)"
  python3 -B crc_fn.py run "$work/run"
  python3 -B crc_fn.py count "$work/count"
} 2>&1 | tee -a "logs/$name.log"
echo "S4-CRC-FN-END $name ok" | tee -a "logs/$name.log"
