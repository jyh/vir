#!/bin/bash
# footprint_guard_test.sh [GUARD] — STATUS-vir row 945 (PREDICTIONS-FOOTPRINT-GUARD-945): exercise footprint_guard.sh's STOP path and
# its footprint parse on FAKES ONLY, and print one line per case. GUARD defaults to tools/footprint_guard.sh beside this file; the
# row's red runs pass the guard as it was before row 945.
#
# SAFETY, by construction: every fake is a symlink to /bin/sleep named `lean` under a fresh scratch directory whose name carries a
# random token, and the guard's NEEDLE is that token, so no other process's command line can match it. This script signals only the
# pids it spawned ($!), never a pid found by a search. Each fake sleeps a bounded time, so a guard that never stops still ends.
#
# Cases:
#   T1 fence   two fakes B (spawned first) and A carry the needle; FOOTPRINT_GUARD_EXE names A's path; LIMIT_GB 0 (any footprint
#              exceeds it). Pass: the guard STOPS A and B survives.
#   T2 control one fake, FOOTPRINT_GUARD_EXE names it, LIMIT_GB 64. Pass: no STOPPED line, MAX > 0, rc 0, the guard ends when the
#              fake exits.
#   T3 TB      `footprint` replaced (PATH) by a fake that prints a `12 TB` line. Pass: UNREADABLE lines, a REFUSED line, rc 3, the
#              fake still alive when the guard exits.
#   T3b empty  the same with a fake `footprint` that prints nothing. Pass: as T3.
#   T4 default T1's two fakes with FOOTPRINT_GUARD_EXE UNSET. Reported, not judged: the default match takes the first lean with
#              the needle, so it names B. The fence is opt-in, and this shows the default is unchanged.
# usage (from brownfield/): bash tools/footprint_guard_test.sh [GUARD]   (rc 0 iff T1, T2, T3 and T3b pass)
set -u
here=$(cd "$(dirname "$0")" && pwd)
guard=${1:-$here/footprint_guard.sh}
tok=fg945-$$-$RANDOM$RANDOM
base=${TMPDIR:-/tmp}
S="$base/$tok"
mkdir -p "$S/a" "$S/b" "$S/fp-tb" "$S/fp-empty" || exit 2
ln -s /bin/sleep "$S/a/lean" && ln -s /bin/sleep "$S/b/lean" || exit 2
printf '#!/bin/sh\necho "lean [$2]: 64-bit    Footprint: 12 TB (16384 bytes per page)"\n' > "$S/fp-tb/footprint"
printf '#!/bin/sh\nexit 0\n' > "$S/fp-empty/footprint"
chmod +x "$S/fp-tb/footprint" "$S/fp-empty/footprint"
: > "$S/build.log"
fails=0
alive() { kill -0 "$1" 2>/dev/null && echo alive || echo gone; }
stop() { kill -TERM "$1" 2>/dev/null; wait "$1" 2>/dev/null; }
stopped_pid() { sed -n 's/^STOPPED pid=\([0-9]*\) .*/\1/p' "$1" | head -1; }

run_two() {   # $1 case name, $2 fence (1 or 0): spawn B then A, run the guard at LIMIT_GB 0
  "$S/b/lean" 30 & local b=$!
  "$S/a/lean" 30 & local a=$!
  sleep 1
  if [ "$2" = 1 ]; then
    FOOTPRINT_GUARD_EXE="$S/a/lean" bash "$guard" "$tok" 0 "$S/build.log" > "$S/$1.out" 2>&1
  else
    env -u FOOTPRINT_GUARD_EXE bash "$guard" "$tok" 0 "$S/build.log" > "$S/$1.out" 2>&1
  fi
  local rc=$? s; s=$(stopped_pid "$S/$1.out")
  local who=none; [ "$s" = "$a" ] && who=A; [ "$s" = "$b" ] && who=B; [ -n "$s" ] && [ "$who" = none ] && who=OTHER
  local la lb; la=$(alive "$a"); lb=$(alive "$b")
  stop "$a"; stop "$b"
  echo "$who $la $lb $rc"
}

r=$(run_two T1 1); set -- $r
v=FAIL; [ "$1" = A ] && [ "$2" = gone ] && [ "$3" = alive ] && v=PASS
[ "$v" = PASS ] || fails=$((fails + 1))
echo "T1 fence    $v  STOPPED=$1 A=$2 B=$3 guard rc=$4"

"$S/a/lean" 8 & a=$!
sleep 1
FOOTPRINT_GUARD_EXE="$S/a/lean" bash "$guard" "$tok" 64 "$S/build.log" > "$S/T2.out" 2>&1; rc=$?
mx=$(sed -n 's/^MAX footprint_kb=\([0-9]*\)$/\1/p' "$S/T2.out")
st=$(grep -c '^STOPPED' "$S/T2.out")
stop "$a"
v=FAIL; [ "$st" = 0 ] && [ -n "$mx" ] && [ "$mx" -gt 0 ] && [ "$rc" = 0 ] && v=PASS
[ "$v" = PASS ] || fails=$((fails + 1))
echo "T2 control  $v  STOPPED lines=$st MAX footprint_kb=${mx:-none} guard rc=$rc"

for c in tb empty; do
  "$S/a/lean" 40 & a=$!
  sleep 1
  PATH="$S/fp-$c:$PATH" FOOTPRINT_GUARD_EXE="$S/a/lean" bash "$guard" "$tok" 0 "$S/build.log" > "$S/T3-$c.out" 2>&1; rc=$?
  la=$(alive "$a")
  un=$(grep -c '^UNREADABLE' "$S/T3-$c.out"); rf=$(grep -c '^REFUSED' "$S/T3-$c.out")
  mx=$(sed -n 's/^MAX footprint_kb=\([0-9]*\)$/\1/p' "$S/T3-$c.out")
  stop "$a"
  v=FAIL; [ "$un" -ge 1 ] && [ "$rf" = 1 ] && [ "$rc" = 3 ] && [ "$la" = alive ] && v=PASS
  [ "$v" = PASS ] || fails=$((fails + 1))
  n=T3; [ "$c" = empty ] && n=T3b
  printf '%-11s %s  UNREADABLE lines=%s REFUSED lines=%s MAX footprint_kb=%s fake=%s guard rc=%s\n' \
    "$n $c" "$v" "$un" "$rf" "${mx:-none}" "$la" "$rc"
done

r=$(run_two T4 0); set -- $r
echo "T4 default  (reported)  STOPPED=$1 A=$2 B=$3 guard rc=$4"

find "$S" -depth -delete
echo "footprint_guard_test: $((4 - fails)) of 4 pass"
[ "$fails" = 0 ]
