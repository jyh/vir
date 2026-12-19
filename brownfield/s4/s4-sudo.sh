#!/bin/bash
# s4-sudo.sh NAME WORK: the loop of CVE-2021-3156 as bytes, run: the fix, the fix hardened, the original, and the original with checks (PREDICTIONS-S4-SUDO.md). Stops at the first failure.
# XED = an Intel XED install · SALTBUILD = the build wrapper. The Lean step is one saltbuild run in this project, about a minute. Log logs/NAME.log, never overwritten.
set -euo pipefail
name=$1; work=$2; here=$(cd "$(dirname "$0")" && pwd); cd "$here"
: "${XED:?}" "${SALTBUILD:?}"
[ -e "logs/$name.log" ] && { echo "REFUSED: logs/$name.log exists"; exit 3; }
mkdir -p "$work" logs; work=$(cd "$work" && pwd)
python3 -B sudo_test.py pairs "$work/pairs.tsv"
rc=0; (cd .. && S4_OUT="$work/list" S4_PAIRS="$work/pairs.tsv" S4_DIFF="$work/diff" "$SALTBUILD" "$here/EmitSudo.lean") > "$work/full.log" 2>&1 || rc=$?
{ echo "s4-sudo.sh: EmitSudo.lean sha256 $(shasum -a 256 < EmitSudo.lean | cut -c1-16) full log $(wc -c < "$work/full.log" | tr -d ' ') bytes sha256 $(shasum -a 256 < "$work/full.log" | cut -c1-16)"
  grep -E '^S4-|EmitSudo\.lean:|saltbuild (COUNTS|EXIT)' "$work/full.log" | sed -E 's#/[^ :]*/brownfield/#brownfield/#g'; } > "logs/$name.log"
[ "$rc" = 0 ] || { tail -5 "logs/$name.log"; exit 1; }
cc -O1 -Wall -I"$XED/include" decode.c "$XED/lib/libxed.a" -o "$work/decode"
one() {
  p=$1
  python3 -B sudo_test.py sites "$work/list.$p" "$work/diff.$p" "$work/sudo-$p.sites.tsv"
  python3 asm.py table "$work/list.$p" "$work/lengths.$p"
  python3 asm.py image "$work/list.$p" "$work/lengths.$p" "$work/sudo-$p"
  cmp "$work/sudo-$p.P.bin" "image/sudo-$p.P.bin"
  cmp "$work/sudo-$p.sites.tsv" "image/sudo-$p.sites.tsv"
  echo 'the committed image and fields are these'
  "$work/decode" "image/sudo-$p.P.bin" 35184372088832 2>/dev/null > "$work/$p.dec"
  python3 compare.py "$work/list.$p" P "$work/$p.dec" > "$work/$p.cmp"; echo "SD1 $(head -1 "$work/$p.cmp")"
}
export work; pids=()
for p in fixed fixedj orig origchk; do (set -e; one $p) > "$work/$p.txt" 2>&1 & pids+=($!); done       # they do not depend on each other
bad=0; for q in "${pids[@]}"; do wait "$q" || bad=1; done
for p in fixed fixedj orig origchk; do sed "s/^/$p: /" "$work/$p.txt"; done | tee -a "logs/$name.log"
[ "$bad" = 0 ] || { echo "S4-SUDO-END $name NOT OK" | tee -a "logs/$name.log"; exit 1; }
python3 -B sudo_test.py run "$work/run" image 2>&1 | tee -a "logs/$name.log"
echo "S4-SUDO-END $name ok" | tee -a "logs/$name.log"
