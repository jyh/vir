#!/bin/bash
# footprint_guard_test.sh [GUARD] — STATUS-vir rows 945 and 949 (PREDICTIONS-FOOTPRINT-GUARD-945, -949): exercise
# footprint_guard.sh's STOP path, its footprint parse and its fences on FAKES ONLY, and print one line per case. GUARD defaults to
# tools/footprint_guard.sh beside this file; a row's red runs pass the guard as it was before that row.
#
# SAFETY, by construction: every fake is a symlink to /bin/sleep named `lean` under a fresh scratch directory whose name carries a
# random token, and the guard's NEEDLE is that token, so no other process's command line can match it. This script signals only the
# pids it spawned ($!), never a pid found by a search. Each fake sleeps a bounded time, so a guard that never stops still ends.
#
# ROOT (row 949): the guard's default fence is the lean process's working directory under the guard's own project root, the
# directory above tools/ (ROOT below). Every fake runs with its cwd set: ROOT for the fakes the guard should see, a scratch
# directory outside ROOT for the one it must not see. A fake whose cwd is ROOT is a sleep; it opens nothing there.
#
# Cases (pass/fail):
#   T1 fence   two fakes B (spawned first) and A, both in ROOT; FOOTPRINT_GUARD_EXE names A's path; LIMIT_GB 0. Pass: the guard
#              STOPS A and B survives.
#   T2 control one fake in ROOT, FOOTPRINT_GUARD_EXE names it, LIMIT_GB 64. Pass: no STOPPED line, MAX > 0, rc 0, the guard ends
#              when the fake exits.
#   T3 TB      `footprint` replaced (PATH) by a fake that prints a `12 TB` line. Pass: UNREADABLE lines, a REFUSED line, rc 3, the
#              fake still alive when the guard exits.
#   T3b empty  the same with a fake `footprint` that prints nothing. Pass: as T3.
#   T5 root    (row 949) O (cwd outside ROOT, spawned first) and P (cwd ROOT) carry the needle; NO fence variable is set; LIMIT_GB
#              0. Pass: the guard STOPS P and O survives, and prints a SKIPPED line for O.
#   T7 no root (row 949) FOOTPRINT_GUARD_ROOT names a directory that does not exist. Pass: REFUSED, rc 4.
# Every case has its own log, and a timer writes `saltbuild EXIT=0` to it after the case's fakes have ended, so a guard that sees
# nothing still ends.
# Cases (reported, not judged):
#   T4 default T1's two fakes, both in ROOT, with FOOTPRINT_GUARD_EXE unset: the first lean with the needle in ROOT, B.
#   T6 opt-out T5's two fakes with FOOTPRINT_GUARD_ROOT=any: the old reach, the first lean with the needle anywhere, O.
# usage (from brownfield/): bash tools/footprint_guard_test.sh [GUARD]   (rc 0 iff T1, T2, T3, T3b, T5 and T7 pass)
set -u
here=$(cd "$(dirname "$0")" && pwd)
ROOT=$(cd "$here/.." && pwd -P)
guard=${1:-$here/footprint_guard.sh}
tok=fg949-$$-$RANDOM$RANDOM
base=${TMPDIR:-/tmp}
S="$base/$tok"
mkdir -p "$S/a" "$S/b" "$S/o" "$S/p" "$S/other" "$S/fp-tb" "$S/fp-empty" || exit 2
for d in a b o p; do ln -s /bin/sleep "$S/$d/lean" || exit 2; done
printf '#!/bin/sh\necho "lean [$2]: 64-bit    Footprint: 12 TB (16384 bytes per page)"\n' > "$S/fp-tb/footprint"
printf '#!/bin/sh\nexit 0\n' > "$S/fp-empty/footprint"
chmod +x "$S/fp-tb/footprint" "$S/fp-empty/footprint"
fails=0
alive() { kill -0 "$1" 2>/dev/null && echo alive || echo gone; }
stop() { kill -TERM "$1" 2>/dev/null; wait "$1" 2>/dev/null; }
stopped_pid() { sed -n 's/^STOPPED pid=\([0-9]*\) .*/\1/p' "$1" | head -1; }
spawn() { (cd "$1" && exec "$2" "$3") & }   # spawn DIR FAKE SECONDS: the fake runs with cwd DIR; its pid is $!
timer() { : > "$1"; ( sleep "$2"; echo 'saltbuild EXIT=0' >> "$1" ) & }   # timer LOG SECONDS: a guard that sees nothing still ends

run_two() {   # $1 case name, $2 fence (1 or 0): spawn B then A, both in ROOT, run the guard at LIMIT_GB 0
  spawn "$ROOT" "$S/b/lean" 30; local b=$!
  spawn "$ROOT" "$S/a/lean" 30; local a=$!
  sleep 1
  timer "$S/$1.log" 40; local t=$!
  if [ "$2" = 1 ]; then
    FOOTPRINT_GUARD_EXE="$S/a/lean" bash "$guard" "$tok" 0 "$S/$1.log" > "$S/$1.out" 2>&1
  else
    env -u FOOTPRINT_GUARD_EXE -u FOOTPRINT_GUARD_ROOT bash "$guard" "$tok" 0 "$S/$1.log" > "$S/$1.out" 2>&1
  fi
  local rc=$? s; s=$(stopped_pid "$S/$1.out")
  local who=none; [ "$s" = "$a" ] && who=A; [ "$s" = "$b" ] && who=B; [ -n "$s" ] && [ "$who" = none ] && who=OTHER
  local la lb; la=$(alive "$a"); lb=$(alive "$b")
  stop "$a"; stop "$b"; stop "$t"
  echo "$who $la $lb $rc"
}

run_root() {  # $1 case name, $2 FOOTPRINT_GUARD_ROOT value ('' = unset): spawn O (outside ROOT) then P (in ROOT)
  spawn "$S/other" "$S/o/lean" 40; local o=$!
  spawn "$ROOT" "$S/p/lean" 40; local p=$!
  sleep 1
  timer "$S/$1.log" 20; local t=$!
  if [ -z "$2" ]; then
    env -u FOOTPRINT_GUARD_EXE -u FOOTPRINT_GUARD_ROOT bash "$guard" "$tok" 0 "$S/$1.log" > "$S/$1.out" 2>&1
  else
    env -u FOOTPRINT_GUARD_EXE FOOTPRINT_GUARD_ROOT="$2" bash "$guard" "$tok" 0 "$S/$1.log" > "$S/$1.out" 2>&1
  fi
  local rc=$? s; s=$(stopped_pid "$S/$1.out")
  local who=none; [ "$s" = "$o" ] && who=O; [ "$s" = "$p" ] && who=P; [ -n "$s" ] && [ "$who" = none ] && who=OTHER
  local lo lp; lo=$(alive "$o"); lp=$(alive "$p")
  local sk; sk=$(grep -c "^SKIPPED pid=$o " "$S/$1.out")
  stop "$o"; stop "$p"; stop "$t"
  echo "$who $lo $lp $rc $sk"
}

r=$(run_two T1 1); set -- $r
v=FAIL; [ "$1" = A ] && [ "$2" = gone ] && [ "$3" = alive ] && v=PASS
[ "$v" = PASS ] || fails=$((fails + 1))
echo "T1 fence    $v  STOPPED=$1 A=$2 B=$3 guard rc=$4"

spawn "$ROOT" "$S/a/lean" 8; a=$!
sleep 1
timer "$S/T2.log" 20; t=$!
FOOTPRINT_GUARD_EXE="$S/a/lean" bash "$guard" "$tok" 64 "$S/T2.log" > "$S/T2.out" 2>&1; rc=$?
mx=$(sed -n 's/^MAX footprint_kb=\([0-9]*\)$/\1/p' "$S/T2.out")
st=$(grep -c '^STOPPED' "$S/T2.out")
stop "$a"; stop "$t"
v=FAIL; [ "$st" = 0 ] && [ -n "$mx" ] && [ "$mx" -gt 0 ] && [ "$rc" = 0 ] && v=PASS
[ "$v" = PASS ] || fails=$((fails + 1))
echo "T2 control  $v  STOPPED lines=$st MAX footprint_kb=${mx:-none} guard rc=$rc"

for c in tb empty; do
  spawn "$ROOT" "$S/a/lean" 40; a=$!
  sleep 1
  timer "$S/T3-$c.log" 45; t=$!
  PATH="$S/fp-$c:$PATH" FOOTPRINT_GUARD_EXE="$S/a/lean" bash "$guard" "$tok" 0 "$S/T3-$c.log" > "$S/T3-$c.out" 2>&1; rc=$?
  la=$(alive "$a")
  un=$(grep -c '^UNREADABLE' "$S/T3-$c.out"); rf=$(grep -c '^REFUSED' "$S/T3-$c.out")
  mx=$(sed -n 's/^MAX footprint_kb=\([0-9]*\)$/\1/p' "$S/T3-$c.out")
  stop "$a"; stop "$t"
  v=FAIL; [ "$un" -ge 1 ] && [ "$rf" = 1 ] && [ "$rc" = 3 ] && [ "$la" = alive ] && v=PASS
  [ "$v" = PASS ] || fails=$((fails + 1))
  n=T3; [ "$c" = empty ] && n=T3b
  printf '%-11s %s  UNREADABLE lines=%s REFUSED lines=%s MAX footprint_kb=%s fake=%s guard rc=%s\n' \
    "$n $c" "$v" "$un" "$rf" "${mx:-none}" "$la" "$rc"
done

r=$(run_two T4 0); set -- $r
echo "T4 default  (reported)  STOPPED=$1 A=$2 B=$3 guard rc=$4"

r=$(run_root T5 ''); set -- $r
v=FAIL; [ "$1" = P ] && [ "$2" = alive ] && [ "$3" = gone ] && v=PASS
[ "$v" = PASS ] || fails=$((fails + 1))
echo "T5 root     $v  STOPPED=$1 O=$2 P=$3 guard rc=$4 SKIPPED(O)=$5"

r=$(run_root T6 any); set -- $r
echo "T6 opt-out  (reported)  STOPPED=$1 O=$2 P=$3 guard rc=$4 SKIPPED(O)=$5"

timer "$S/T7.log" 5; t=$!
env -u FOOTPRINT_GUARD_EXE FOOTPRINT_GUARD_ROOT="$S/missing" bash "$guard" "$tok" 0 "$S/T7.log" > "$S/T7.out" 2>&1; rc=$?
rf=$(grep -c '^REFUSED' "$S/T7.out")
stop "$t"
v=FAIL; [ "$rc" = 4 ] && [ "$rf" = 1 ] && v=PASS
[ "$v" = PASS ] || fails=$((fails + 1))
echo "T7 no root  $v  REFUSED lines=$rf guard rc=$rc"

find "$S" -depth -delete
echo "footprint_guard_test: $((6 - fails)) of 6 pass"
[ "$fails" = 0 ]
