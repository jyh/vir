#!/bin/bash
# footprint_guard.sh NEEDLE LIMIT_GB LOG — row 805 (after bf-847, kent's box watch @129,829,147): watch a build's lean process by its
# PHYSICAL FOOTPRINT (macOS `footprint`, the figure the compressor does not halve; RSS read 17.9 GB where the footprint was 69 GB),
# and stop it with TERM, by pid, when the footprint passes LIMIT_GB. NEEDLE is a fixed string of the lean command line (the file).
# It prints one line per sample (`<epoch> pid=<pid> footprint=<value> <unit>`), the maximum, and a STOPPED line if it acted.
# It exits when the build's log carries `saltbuild EXIT=` or no matching process remains after one was seen.
# Row 945 (PREDICTIONS-FOOTPRINT-GUARD-945; tested on fakes only by tools/footprint_guard_test.sh):
# - FENCE, opt-in: with FOOTPRINT_GUARD_EXE set, only a process whose executable (the command line's first word) EQUALS it is
#   watched or signalled.
# - A `footprint` line that does not read `Footprint: <number> <KB|MB|GB>` is no longer read as 0: it prints UNREADABLE (a pid
#   already gone is skipped), and 3 in a row print REFUSED and exit rc 3, because a guard that cannot read is blind.
# Row 949 (PREDICTIONS-FOOTPRINT-GUARD-949; the same test): THE FENCE IS ON BY DEFAULT, by working directory. A lean is watched
#   only when its cwd (lsof -d cwd) is ROOT or below it; ROOT defaults to this guard's own project root (the directory above
#   tools/), because every lean a build starts runs in the directory the build was started from (lake's compile spawn sets no
#   cwd; saltbuild does not cd). A needle-matching lean outside ROOT prints one SKIPPED line. FOOTPRINT_GUARD_ROOT=<dir> moves
#   the fence; FOOTPRINT_GUARD_ROOT=any is the opt-out (any lean holding NEEDLE, the old reach); a ROOT that is not a directory
#   prints REFUSED and exits rc 4. Not the toolchain's path: `lake env lean` (the audit arm) spawns a bare `lean`, so a path
#   fence never sees an audit, and salt shares the toolchain.
needle=${1:?usage: footprint_guard.sh NEEDLE LIMIT_GB LOG}
limit=${2:?usage: footprint_guard.sh NEEDLE LIMIT_GB LOG}
log=${3:?usage: footprint_guard.sh NEEDLE LIMIT_GB LOG}
exe=${FOOTPRINT_GUARD_EXE:-}
root=${FOOTPRINT_GUARD_ROOT:-$(cd "$(dirname "$0")/.." && pwd -P)}
if [ "$root" != any ]; then
  root=$(cd "$root" 2>/dev/null && pwd -P) || { echo "REFUSED: FOOTPRINT_GUARD_ROOT=[${FOOTPRINT_GUARD_ROOT:-}] is not a directory (rc 4)"; exit 4; }
fi
seen=0; maxkb=0; bad=0; skipped=" "
while :; do
  grep -qF 'saltbuild EXIT=' "$log" 2>/dev/null && break
  # the lean process by its EXECUTABLE, read as the command line's FIRST WORD, for audit (`lean -M …`) and module builds alike.
  # bf-852's first form required `lean -M` and read NOTHING for a module build. Its second form read `comm`, which
  # `ps -axo pid=,comm=,command=` truncates to 16 characters (of the toolchain's absolute path) when lake runs lean by it. So it
  # read NOTHING for module build bf-865 (MAX 0) while that build's footprint was 21 GB by hand. A control with a fake `lean`
  # at a long path: the comm form matched nothing, this form matched its pid (row 807, the 193rd head).
  cands=$(ps -axo pid=,command= | grep -F -- "$needle" | awk -v e="$exe" '(e != "" && $2 == e) || (e == "" && $2 ~ /(^|\/)lean$/) {print $1}')
  pid=""
  for c in $cands; do
    [ "$root" = any ] && { pid=$c; break; }
    cwd=$(lsof -a -p "$c" -d cwd -Fn 2>/dev/null | sed -n 's/^n//p' | head -1)
    case "$cwd/" in "$root"/*) pid=$c; break ;; esac
    case "$skipped" in *" $c "*) ;; *) skipped="$skipped$c "; echo "SKIPPED pid=$c cwd=[$cwd] (outside $root)" ;; esac
  done
  if [ -z "$pid" ]; then
    [ "$seen" = 1 ] && break
    sleep 2; continue
  fi
  seen=1
  line=$(footprint -p "$pid" 2>/dev/null | grep -F 'Footprint:' | head -1)
  if ! printf '%s\n' "$line" | grep -qE 'Footprint: [0-9.]+ [KMG]B'; then
    kill -0 "$pid" 2>/dev/null || continue   # the process ended between ps and footprint: no reading, and not a failure
    bad=$((bad + 1))
    echo "UNREADABLE pid=$pid line=[$line]"
    if [ "$bad" -ge 3 ]; then
      echo "REFUSED: footprint unreadable for pid=$pid in $bad samples in a row; the guard is blind and stops watching (rc 3)"
      echo "MAX footprint_kb=$maxkb"
      exit 3
    fi
    sleep 5; continue
  fi
  bad=0
  val=$(printf '%s\n' "$line" | sed -E 's/.*Footprint: ([0-9.]+) ([KMG]B).*/\1 \2/')
  num=${val% *}; unit=${val#* }
  case "$unit" in
    KB) kb=${num%.*} ;;
    MB) kb=$(awk -v n="$num" 'BEGIN{printf "%d", n*1024}') ;;
    GB) kb=$(awk -v n="$num" 'BEGIN{printf "%d", n*1024*1024}') ;;
    *) kb=0 ;;
  esac
  [ "$kb" -gt "$maxkb" ] && maxkb=$kb
  echo "$(date +%s) pid=$pid footprint=$val"
  if [ "$kb" -gt $((limit * 1024 * 1024)) ]; then
    kill -TERM "$pid" 2>/dev/null
    echo "STOPPED pid=$pid at footprint=$val (limit ${limit} GB)"
    break
  fi
  sleep 5
done
echo "MAX footprint_kb=$maxkb"
