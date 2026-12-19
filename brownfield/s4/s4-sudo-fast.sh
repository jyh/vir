#!/bin/bash
# s4-sudo-fast.sh NAME WORK: sudo's fixed loop after the pass of FieldReads.lean, plain and hardened, as bytes, run beside the two programs before it
# (PREDICTIONS-FIELD-READS-ALL.md, FA12). Stops at the first failure. The road is s4-sudo.sh's; the printer is EmitSudo.lean's own text with three changes, made here.
# XED = an Intel XED install · SALTBUILD = the build wrapper. Log logs/NAME.log, never overwritten.
set -euo pipefail
name=$1; work=$2; here=$(cd "$(dirname "$0")" && pwd); cd "$here"
: "${XED:?}" "${SALTBUILD:?}"
[ -e "logs/$name.log" ] && { echo "REFUSED: logs/$name.log exists"; exit 3; }
mkdir -p "$work" logs; work=$(cd "$work" && pwd)
python3 -B sudo_test.py pairs "$work/pairs.tsv"
python3 -B sudo_fast.py printer EmitSudo.lean "$work/EmitSudoFast.lean"
rc=0; (cd .. && S4_OUT="$work/list" S4_PAIRS="$work/pairs.tsv" S4_DIFF="$work/diff" "$SALTBUILD" "$work/EmitSudoFast.lean") > "$work/full.log" 2>&1 || rc=$?
{ echo "s4-sudo-fast.sh: EmitSudo.lean sha256 $(shasum -a 256 < EmitSudo.lean | cut -c1-16) full log $(wc -c < "$work/full.log" | tr -d ' ') bytes sha256 $(shasum -a 256 < "$work/full.log" | cut -c1-16)"
  grep -E '^S4-|saltbuild (COUNTS|EXIT)' "$work/full.log"; } > "logs/$name.log"
[ "$rc" = 0 ] || { grep -E 'error' "$work/full.log" | head -5; exit 1; }
cc -O1 -Wall -I"$XED/include" decode.c "$XED/lib/libxed.a" -o "$work/decode"
one() {
  p=$1
  python3 -B sudo_test.py sites "$work/list.$p" "$work/diff.$p" "$work/sudo-$p.sites.tsv"
  python3 asm.py table "$work/list.$p" "$work/lengths.$p"
  python3 asm.py image "$work/list.$p" "$work/lengths.$p" "$work/sudo-$p"
  [ -e "image/sudo-$p.P.bin" ] || { cp "$work/sudo-$p.P.bin" "image/sudo-$p.P.bin"; cp "$work/sudo-$p.sites.tsv" "image/sudo-$p.sites.tsv"; echo 'the image is new'; }
  cmp "$work/sudo-$p.P.bin" "image/sudo-$p.P.bin"
  cmp "$work/sudo-$p.sites.tsv" "image/sudo-$p.sites.tsv"
  echo 'the committed image and fields are these'
  "$work/decode" "image/sudo-$p.P.bin" 35184372088832 2>/dev/null > "$work/$p.dec"
  python3 compare.py "$work/list.$p" P "$work/$p.dec" > "$work/$p.cmp"; echo "XED $(head -1 "$work/$p.cmp")"
}
export work; pids=()
for p in fixedfast fixedjfast; do (set -e; one $p) > "$work/$p.txt" 2>&1 & pids+=($!); done
bad=0; for q in "${pids[@]}"; do wait "$q" || bad=1; done
for p in fixedfast fixedjfast; do sed "s/^/$p: /" "$work/$p.txt"; done | tee -a "logs/$name.log"
[ "$bad" = 0 ] || { echo "S4-SUDO-FAST-END $name NOT OK" | tee -a "logs/$name.log"; exit 1; }
python3 -B sudo_fast.py run "$work/run" image 2>&1 | tee -a "logs/$name.log"
echo "S4-SUDO-FAST-END $name ok" | tee -a "logs/$name.log"
