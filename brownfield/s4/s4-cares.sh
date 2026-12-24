#!/bin/bash
# s4-cares.sh NAME WORK: the name writer of c-ares 1.11.0 as bytes, run, plain and with bounds checks (PREDICTIONS-S4-CARES.md). Stops at the first failure.
# XED = an Intel XED install · SALTBUILD = the build wrapper. The Lean step is one saltbuild run in this project. Log logs/NAME.log, never overwritten.
# An image that image/ does not have yet is put there, and the log says so; one that is there has to be the same, byte for byte.
set -euo pipefail
name=$1; work=$2; here=$(cd "$(dirname "$0")" && pwd); cd "$here"
: "${XED:?}" "${SALTBUILD:?}"
[ -e "logs/$name.log" ] && { echo "REFUSED: logs/$name.log exists"; exit 3; }
mkdir -p "$work" logs; work=$(cd "$work" && pwd)
[ -e "$work/run" ] && { echo "REFUSED: $work/run exists"; exit 3; }
rc=0; (cd .. && S4_OUT="$work/list" "$SALTBUILD" "$here/EmitCares.lean") > "$work/full.log" 2>&1 || rc=$?
{ echo "s4-cares.sh: EmitCares.lean sha256 $(shasum -a 256 < EmitCares.lean | cut -c1-16) full log $(wc -c < "$work/full.log" | tr -d ' ') bytes sha256 $(shasum -a 256 < "$work/full.log" | cut -c1-16)"
  grep -E '^S4-|EmitCares\.lean:|saltbuild (COUNTS|EXIT)' "$work/full.log" | sed -E 's#/[^ :]*/brownfield/#brownfield/#g'; } > "logs/$name.log"
[ "$rc" = 0 ] || { tail -5 "logs/$name.log"; exit 1; }
cc -O1 -Wall -I"$XED/include" decode.c "$XED/lib/libxed.a" -o "$work/decode"
one() {
  p=$1
  python3 asm.py table "$work/list.$p" "$work/lengths.$p"
  python3 asm.py image "$work/list.$p" "$work/lengths.$p" "$work/cares-$p"
  if [ -e "image/cares-$p.P.bin" ]; then cmp "$work/cares-$p.P.bin" "image/cares-$p.P.bin"; echo 'the committed image is this one'
  else cp "$work/cares-$p.P.bin" "image/cares-$p.P.bin"; echo 'the image is new: put into image/'; fi
  "$work/decode" "image/cares-$p.P.bin" 35184372088832 2>/dev/null > "$work/$p.dec"
  python3 compare.py "$work/list.$p" P "$work/$p.dec" > "$work/$p.cmp"; echo "CB1 $(head -1 "$work/$p.cmp")"
}
pids=()
for p in plain chk; do (set -e; one $p) > "$work/$p.txt" 2>&1 & pids+=($!); done       # they do not depend on each other
bad=0; for q in "${pids[@]}"; do wait "$q" || bad=1; done
for p in plain chk; do sed "s/^/$p: /" "$work/$p.txt"; done | tee -a "logs/$name.log"
[ "$bad" = 0 ] || { echo "S4-CARES-END $name NOT OK" | tee -a "logs/$name.log"; exit 1; }
python3 -I -B cares_test.py "$work/run" image 2>&1 | tee -a "logs/$name.log"
echo "S4-CARES-END $name ok" | tee -a "logs/$name.log"
