#!/bin/bash
# s4-wrap.sh NAME WORK: the wrapper of `crc32_wrapped` as bytes (STATUS-vir row 1000, PREDICTIONS-WRAPPER addendum 6): print it with EmitWrap.lean
# (two passes: the assembler's lengths), assemble it and the three controls, read each back with XED against Lean's `repr`, and run them from C on
# crc_test.py's 693 inputs (wrap_bytes.py run). Stops at the first failure. XED = an Intel XED install · SALTBUILD = the build wrapper.
# Log logs/NAME.log, never overwritten.
set -euo pipefail
name=$1; work=$2; here=$(cd "$(dirname "$0")" && pwd); cd "$here"
: "${XED:?}" "${SALTBUILD:?}"
[ -e "logs/$name.log" ] && { echo "REFUSED: logs/$name.log exists"; exit 3; }
mkdir -p "$work" logs; work=$(cd "$work" && pwd)
python3 -I wrap_bytes.py printer EmitCrc.lean "$work/EmitWrap.lean"
lean() {   # lean TABLES PREFIX: one run of the printer
  rc=0; (cd .. && S4_TABLE="$1" S4_OUT="$2" "$SALTBUILD" "$work/EmitWrap.lean") > "$2.log" 2>&1 || rc=$?
  [ "$rc" = 0 ] || { grep -E 'error|EXIT' "$2.log" | head -5; exit 1; }
}
if [ ! -e lengths-wrap.tsv ]; then   # the first time: a pass with the program's lengths only, to learn the wrapper's texts
  lean "$here/lengths-crc-fn.tsv" "$work/p1"
  python3 -I wrap_bytes.py combine "$work/p1.all.tsv" "$work/p1.wrap.tsv" "$work/p1.wx1.tsv" "$work/p1.wx2.tsv" "$work/p1.wx3.tsv"
  python3 asm.py table "$work/p1.all.tsv" lengths-wrap.tsv
fi
lean "$here/lengths-crc-fn.tsv:$here/lengths-wrap.tsv" "$work/p2"
{ echo "s4-wrap.sh: EmitWrap.lean sha256 $(shasum -a 256 < "$work/EmitWrap.lean" | cut -c1-16) lengths-wrap.tsv sha256 $(shasum -a 256 < lengths-wrap.tsv | cut -c1-16)"
  grep -E '^S4-WRAP|saltbuild (COUNTS|EXIT)' "$work/p2.log"; } > "logs/$name.log"
{
  cc -O1 -Wall -I"$XED/include" decode.c "$XED/lib/libxed.a" -o "$work/decode"
  mkdir -p "$work/img"
  for v in wrap wx1 wx2 wx3; do
    python3 asm.py image "$work/p2.$v.tsv" lengths-wrap.tsv "$work/img/$v"
    "$work/decode" "$work/img/$v.P.bin" 35184372023296 2>/dev/null > "$work/dec.$v"
    python3 compare.py "$work/p2.$v.tsv" P "$work/dec.$v" > "$work/cmp.$v.txt" || { echo "NOT EQUAL $v"; cat "$work/cmp.$v.txt"; exit 1; }
    echo "XED $v $(head -1 "$work/cmp.$v.txt")"
  done
  [ -e image/crc32_wrap.P.bin ] || { cp "$work/img/wrap.P.bin" image/crc32_wrap.P.bin; echo 'the image is new'; }
  cmp "$work/img/wrap.P.bin" image/crc32_wrap.P.bin
  echo "wrapper image sha256 $(shasum -a 256 < image/crc32_wrap.P.bin | cut -c1-16) $(wc -c < image/crc32_wrap.P.bin | tr -d ' ') bytes; program image sha256 $(shasum -a 256 < image/crc32_z_fn.P.bin | cut -c1-16) $(wc -c < image/crc32_z_fn.P.bin | tr -d ' ') bytes"
  python3 -I wrap_bytes.py run "$work/run" "$work/img"
} 2>&1 | tee -a "logs/$name.log"
echo "S4-WRAP-END $name ok" | tee -a "logs/$name.log"
