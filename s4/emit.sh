#!/bin/bash
# emit.sh NAME TABLE OUT: run Emit.lean in the k7 project under saltbuild. The kept log is logs/NAME.log (never overwritten): every
# line of the full log except the replayed warnings of the imported libraries, which are counted, with the full log's sha256.
# K7 is the built k7/ project of a checkout of this repository.
set -u
here=$(cd "$(dirname "$0")" && pwd); K7=${K7:?the k7 project directory}
log=$here/logs/$1.log; [ -e "$log" ] && { echo "REFUSED: $log exists"; exit 3; }
export S4_TABLE=$2 S4_OUT=$3 S4_BASE=35184372088832 S4_H=35184388866048 S4_X=35184388870144 S4_ENV0=35188667121648
full=$(mktemp) || exit 4
cd "$K7" && "$K7/../../saltbuild.sh" "$here/Emit.lean" > "$full" 2>&1
rc=$?
{ echo "emit.sh: Emit.lean sha256 $(shasum -a 256 < "$here/Emit.lean" | cut -c1-16) table sha256 $(shasum -a 256 < "$2" | cut -c1-16) full log $(wc -c < "$full" | tr -d ' ') bytes sha256 $(shasum -a 256 < "$full" | cut -c1-16)"
  grep -E -A6 "Emit\.lean:" "$full" | sed -E 's#/[^ :]*/s4/#s4/#g'; grep -E "^S4-EMIT|saltbuild (COUNTS|EXIT)" "$full"; } > "$log"
find "$full" -delete
grep -E "S4-EMIT|error|saltbuild EXIT=" "$log" | head -12; exit $rc
