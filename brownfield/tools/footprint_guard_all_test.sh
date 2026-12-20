#!/bin/bash
# footprint_guard_all_test.sh [GUARD] — STATUS-vir row 1008: footprint_guard_all.py must end on the build's EXIT line even when a
# `footprint -p` call never returns (bf-1225: one call on a lean that had just ended did not return for 10 minutes, and the guard,
# which had no timeout on it, read nothing and never ended). Fakes only: `ps` lists one lean below a scratch ROOT, `lsof` puts its
# cwd there, `footprint` sleeps and prints nothing. No real process is read or signalled: the fake lean's pid is never killed,
# because no footprint is ever read. GUARD defaults to tools/footprint_guard_all.py beside this script.
# PASS: the guard ends within LIMIT_S seconds of the EXIT line and prints its closing line. FAIL otherwise (the guard is stopped by pid).
set -u
here=$(cd "$(dirname "$0")" && pwd)
guard=${1:-$here/footprint_guard_all.py}
limit_s=${LIMIT_S:-25}
scratch=$(mktemp -d "${TMPDIR:-/tmp}/fga-test.XXXXXX") || exit 2
mkdir -p "$scratch/bin" "$scratch/root"
printf '#!/bin/sh\necho "  4242 /fake/toolchain/bin/lean Fake.lean"\n' > "$scratch/bin/ps"
printf '#!/bin/sh\nprintf "p4242\\nn%s\\n" "%s"\n' "%s" "$scratch/root" > "$scratch/bin/lsof"
printf '#!/bin/sh\nsleep %s\n' "${FAKE_SLEEP:-40}" > "$scratch/bin/footprint"
chmod +x "$scratch/bin/ps" "$scratch/bin/lsof" "$scratch/bin/footprint"
log="$scratch/build.log"
: > "$log"
PATH="$scratch/bin:$PATH" FOOTPRINT_GUARD_CALL_TIMEOUT=${FOOTPRINT_GUARD_CALL_TIMEOUT:-5} python3 -I "$guard" 20 "$log" "$scratch/root" > "$scratch/out.txt" 2>&1 &
gp=$!
sleep 2
echo 'saltbuild EXIT=0' >> "$log"
t=0
while [ "$t" -lt "$limit_s" ] && kill -0 "$gp" 2>/dev/null; do sleep 1; t=$((t + 1)); done
if kill -0 "$gp" 2>/dev/null; then
  kill "$gp"
  echo "FAIL hung-footprint: the guard was still running ${limit_s} s after the EXIT line (stopped by pid $gp)"
  rc=1
elif grep -q '^watched ' "$scratch/out.txt"; then
  echo "PASS hung-footprint: the guard ended ${t} s after the EXIT line: $(grep '^watched ' "$scratch/out.txt")"
  rc=0
else
  echo "FAIL hung-footprint: the guard ended without its closing line: $(tr '\n' ' ' < "$scratch/out.txt" | cut -c1-300)"
  rc=1
fi
find "$scratch" -delete 2>/dev/null
exit $rc
