#!/bin/bash
# footprint_guard.sh NEEDLE LIMIT_GB LOG — row 805 (after bf-847, kent's box watch @129,829,147): watch a build's lean process by its
# PHYSICAL FOOTPRINT (macOS `footprint`, the figure the compressor does not halve; RSS read 17.9 GB where the footprint was 69 GB),
# and stop it with TERM, by pid, when the footprint passes LIMIT_GB. NEEDLE is a fixed string of the lean command line (the file).
# It prints one line per sample (`<epoch> pid=<pid> footprint=<value> <unit>`), the maximum, and a STOPPED line if it acted.
# It exits when the build's log carries `saltbuild EXIT=` or no matching process remains after one was seen.
needle=${1:?usage: footprint_guard.sh NEEDLE LIMIT_GB LOG}
limit=${2:?usage: footprint_guard.sh NEEDLE LIMIT_GB LOG}
log=${3:?usage: footprint_guard.sh NEEDLE LIMIT_GB LOG}
seen=0; maxkb=0
while :; do
  grep -qF 'saltbuild EXIT=' "$log" 2>/dev/null && break
  # the lean process by its EXECUTABLE, read as the command line's FIRST WORD, for audit (`lean -M …`) and module builds alike.
  # bf-852's first form required `lean -M` and read NOTHING for a module build. Its second form read `comm`, which
  # `ps -axo pid=,comm=,command=` truncates to 16 characters (of the toolchain's absolute path) when lake runs lean by it. So it
  # read NOTHING for module build bf-865 (MAX 0) while that build's footprint was 21 GB by hand. A control with a fake `lean`
  # at a long path: the comm form matched nothing, this form matched its pid (row 807, the 193rd head).
  pid=$(ps -axo pid=,command= | grep -F -- "$needle" | awk '$2 ~ /(^|\/)lean$/ {print $1}' | head -1)
  if [ -z "$pid" ]; then
    [ "$seen" = 1 ] && break
    sleep 2; continue
  fi
  seen=1
  line=$(footprint -p "$pid" 2>/dev/null | grep -F 'Footprint:' | head -1)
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
