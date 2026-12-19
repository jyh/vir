#!/bin/bash
# emit.sh NAME TABLE OUT: run Emit.lean (or the file S4_LEAN names) in the k7 project under saltbuild. The kept log is logs/NAME.log (never overwritten): every
# line of the full log except the replayed warnings of the imported libraries, which are counted, with the full log's sha256.
# K7 is the built k7/ project of a checkout of this repository. SALTBUILD is the build wrapper. S4_PROG names the program (Emit.lean; default deflate).
set -u
here=$(cd "$(dirname "$0")" && pwd); K7=${K7:?the k7 project directory}
file=${S4_LEAN:-Emit.lean}; log=$here/logs/$1.log; [ -e "$log" ] && { echo "REFUSED: $log exists"; exit 3; }
export S4_TABLE=$2 S4_OUT=$3 S4_BASE=35184372088832 S4_H=35184388866048 S4_X=35184388870144 S4_ENV0=35188667121648
full=$(mktemp) || exit 4
cd "$K7" && "${SALTBUILD:-$K7/../../saltbuild.sh}" "$here/$file" > "$full" 2>&1
rc=$?
{ echo "emit.sh: $file sha256 $(shasum -a 256 < "$here/$file" | cut -c1-16) table sha256 $(shasum -a 256 < "$2" | cut -c1-16) full log $(wc -c < "$full" | tr -d ' ') bytes sha256 $(shasum -a 256 < "$full" | cut -c1-16)"
  grep -E -A6 "${file%.lean}\.lean:" "$full" | sed -E 's#/[^ :]*/s4/#s4/#g'; grep -E "^S4-|^'[^']+' (depends on axioms|does not depend)|saltbuild (COUNTS|EXIT)" "$full"; } > "$log"
find "$full" -delete
grep -E "S4-|error|saltbuild EXIT=" "$log" | head -12; exit $rc
