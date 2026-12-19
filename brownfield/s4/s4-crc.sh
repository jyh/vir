#!/bin/bash
# s4-crc.sh NAME WORK: zlib's crc32_z as bytes, run (PREDICTIONS-S4-CRC32.md), from the Lean theorem's program to the runs. Stops at the first failure.
# XED = an Intel XED install · SALTBUILD = the build wrapper. The Lean step is one saltbuild run in this project, about 80 seconds. Log logs/NAME.log, never overwritten.
set -euo pipefail
name=$1; work=$2; here=$(cd "$(dirname "$0")" && pwd); cd "$here"
: "${XED:?}" "${SALTBUILD:?}"
[ -e "logs/$name.log" ] && { echo "REFUSED: logs/$name.log exists"; exit 3; }
mkdir -p "$work" logs; work=$(cd "$work" && pwd)
python3 -B crc_test.py pairs "$work/pairs.tsv"
rc=0; (cd .. && S4_TABLE="$here/lengths-crc.tsv" S4_OUT="$work/crc.tsv" S4_PAIRS="$work/pairs.tsv" S4_DIFF="$work/crc.diff" "$SALTBUILD" "$here/EmitCrc.lean") > "$work/full.log" 2>&1 || rc=$?
{ echo "s4-crc.sh: EmitCrc.lean sha256 $(shasum -a 256 < EmitCrc.lean | cut -c1-16) full log $(wc -c < "$work/full.log" | tr -d ' ') bytes sha256 $(shasum -a 256 < "$work/full.log" | cut -c1-16)"
  grep -E '^S4-|EmitCrc\.lean:|saltbuild (COUNTS|EXIT)' "$work/full.log" | sed -E 's#/[^ :]*/brownfield/#brownfield/#g'; } > "logs/$name.log"
[ "$rc" = 0 ] || { tail -5 "logs/$name.log"; exit 1; }
{
  python3 -B crc_test.py sites "$work/crc.tsv" "$work/crc.diff" "$work/sites.tsv"
  python3 asm.py table "$work/crc.tsv" "$work/lengths.tsv" && cmp "$work/lengths.tsv" lengths-crc.tsv
  python3 asm.py image "$work/crc.tsv" lengths-crc.tsv "$work/crc"
  cmp "$work/crc.P.bin" image/crc32_z.P.bin
  cmp "$work/sites.tsv" image/crc32_z.sites.tsv
  echo 'the committed image and fields are these'
  cc -O1 -Wall -I"$XED/include" decode.c "$XED/lib/libxed.a" -o "$work/decode"
  "$work/decode" image/crc32_z.P.bin 35184372088832 2>/dev/null > "$work/crc.dec"
  python3 compare.py "$work/crc.tsv" P "$work/crc.dec" > "$work/cb1.txt" || { echo "CB1 NOT EQUAL $(head -2 "$work/cb1.txt" | tr '\n' ' ')"; exit 1; }
  echo "CB1 $(head -1 "$work/cb1.txt")"
  python3 -c "b=bytearray(open('image/crc32_z.P.bin','rb').read()); b[b.index(b'\x0f\x82')+1]=0x83; open('$work/m.bin','wb').write(b)"
  "$work/decode" "$work/m.bin" 35184372088832 2>/dev/null > "$work/m.dec"
  if python3 compare.py "$work/crc.tsv" P "$work/m.dec" > "$work/m.txt"; then echo 'CBX1 NOT SEEN'; exit 1; fi
  echo "CBX1 $(head -2 "$work/m.txt" | tr '\n' ' ' | cut -c1-260)"
  python3 -B crc_test.py run "$work/run" image/crc32_z.P.bin image/crc32_z.sites.tsv
} 2>&1 | tee -a "logs/$name.log"
echo "S4-CRC-END $name ok" | tee -a "logs/$name.log"
