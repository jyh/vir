#!/bin/bash
# s4-crc-fast.sh NAME WORK: crc32_z after the pass of FieldReads.lean, as bytes, run and counted (PREDICTIONS-FIELD-READS.md, PO4 to PO7). Stops at the first failure.
# The road is s4-crc.sh's: Lean prints the program of `crc32_x86_fast` with EmitCrc.lean's own text, two lines of it changed; the assembler; XED decodes the bytes and the
# result is compared with Lean's instructions; then crc_fast.py runs it. XED = an Intel XED install · SALTBUILD = the build wrapper. Log logs/NAME.log, never overwritten.
set -euo pipefail
name=$1; work=$2; here=$(cd "$(dirname "$0")" && pwd); cd "$here"
: "${XED:?}" "${SALTBUILD:?}"
[ -e "logs/$name.log" ] && { echo "REFUSED: logs/$name.log exists"; exit 3; }
mkdir -p "$work" logs; work=$(cd "$work" && pwd)
python3 -B crc_test.py pairs "$work/pairs.tsv"
[ "$(grep -cxF 'import Brownfield.S2B.X86Cv' EmitCrc.lean)" = 1 ] && [ "$(grep -cxF 'def low (crc len : Int) := lower2T Γc (eTy crc len) []' EmitCrc.lean)" = 1 ] || { echo 'EmitCrc.lean is not the text that this script changes'; exit 1; }
sed -e 's/^import Brownfield\.S2B\.X86Cv$/import Brownfield.S2B.X86CvFast/' \
    -e 's/^def low (crc len : Int) := lower2T Γc (eTy crc len) \[\]$/def low (crc len : Int) := (Brownfield.S2BX.fMain crc len, Brownfield.S2BX.fTbl crc len)/' EmitCrc.lean > "$work/EmitCrcFast.lean"
lean() {   # lean TABLE: one run of the printer
  rc=0; (cd .. && S4_TABLE="$1" S4_OUT="$work/crc.tsv" S4_PAIRS="$work/pairs.tsv" S4_DIFF="$work/crc.diff" "$SALTBUILD" "$work/EmitCrcFast.lean") > "$work/full.log" 2>&1 || rc=$?
  [ "$rc" = 0 ] || { grep -E 'error|EXIT' "$work/full.log" | head -5; exit 1; }
}
if [ ! -e lengths-crc-fast.tsv ]; then   # the first time: a pass with no lengths, to learn the texts
  : > "$work/none.tsv"; lean "$work/none.tsv"; python3 asm.py table "$work/crc.tsv" lengths-crc-fast.tsv
fi
lean "$here/lengths-crc-fast.tsv"
{ echo "s4-crc-fast.sh: EmitCrc.lean sha256 $(shasum -a 256 < EmitCrc.lean | cut -c1-16) full log $(wc -c < "$work/full.log" | tr -d ' ') bytes sha256 $(shasum -a 256 < "$work/full.log" | cut -c1-16)"
  grep -E '^S4-|saltbuild (COUNTS|EXIT)' "$work/full.log"; } > "logs/$name.log"
{
  python3 -B crc_test.py sites "$work/crc.tsv" "$work/crc.diff" "$work/sites.tsv"
  python3 asm.py table "$work/crc.tsv" "$work/lengths.tsv" && cmp "$work/lengths.tsv" lengths-crc-fast.tsv
  python3 asm.py image "$work/crc.tsv" lengths-crc-fast.tsv "$work/crc"
  [ -e image/crc32_z_fast.P.bin ] || { cp "$work/crc.P.bin" image/crc32_z_fast.P.bin; cp "$work/sites.tsv" image/crc32_z_fast.sites.tsv; echo 'the image is new'; }
  cmp "$work/crc.P.bin" image/crc32_z_fast.P.bin
  cmp "$work/sites.tsv" image/crc32_z_fast.sites.tsv
  echo 'the committed image and fields are these'
  cc -O1 -Wall -I"$XED/include" decode.c "$XED/lib/libxed.a" -o "$work/decode"
  "$work/decode" image/crc32_z_fast.P.bin 35184372088832 2>/dev/null > "$work/crc.dec"
  python3 compare.py "$work/crc.tsv" P "$work/crc.dec" > "$work/cb1.txt" || { echo "NOT EQUAL $(head -2 "$work/cb1.txt" | tr '\n' ' ')"; exit 1; }
  echo "XED $(head -1 "$work/cb1.txt")"
  python3 -B crc_fast.py "$work/run"
} 2>&1 | tee -a "logs/$name.log"
echo "S4-CRC-FAST-END $name ok" | tee -a "logs/$name.log"
