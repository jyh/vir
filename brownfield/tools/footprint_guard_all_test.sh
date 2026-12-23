#!/bin/bash
# footprint_guard_all_test.sh [GUARD] — STATUS-vir row 1008: footprint_guard_all.py must end on the build's EXIT line even when a
# call it makes never returns (bf-1225: one `footprint -p` on a lean that had just ended did not return for 10 minutes, and the
# guard, which had no timeout on it, read nothing and never ended). Fakes only: `ps` lists one lean below a scratch ROOT, `lsof`
# puts its cwd there. Two shapes, one guard run each: hung-footprint (`footprint` sleeps; the guard of rows 1008 to 1010 called
# it) and hung-lsof (`lsof` sleeps; since row 1011 the guard reads the footprint by a system call, and lsof is the call left that
# can hang). No real process is signalled: the fake lean's pid is 999999, above the pids XNU assigns (at most 99999; the largest
# listed on 2026-12-19 was 99289), so no process has it and a read of its footprint by system call fails (ESRCH, measured). GUARD defaults to tools/footprint_guard_all.py beside this script.
# PASS per shape: the guard ends within LIMIT_S seconds of the EXIT line and prints its closing line. FAIL otherwise (stopped by pid).
set -u
here=$(cd "$(dirname "$0")" && pwd)
guard=${1:-$here/footprint_guard_all.py}
limit_s=${LIMIT_S:-25}
rc=0
for shape in hung-footprint hung-lsof; do
  scratch=$(mktemp -d "${TMPDIR:-/tmp}/fga-test.XXXXXX") || exit 2
  mkdir -p "$scratch/bin" "$scratch/root"
  printf '#!/bin/sh\necho "  999999 /fake/toolchain/bin/lean Fake.lean"\n' > "$scratch/bin/ps"
  if [ "$shape" = hung-lsof ]; then
    printf '#!/bin/sh\nexec sleep %s\n' "${FAKE_SLEEP:-40}" > "$scratch/bin/lsof"
  else
    printf '#!/bin/sh\nprintf "p999999\\nn%s\\n" "%s"\n' "%s" "$scratch/root" > "$scratch/bin/lsof"
  fi
  printf '#!/bin/sh\nexec sleep %s\n' "${FAKE_SLEEP:-40}" > "$scratch/bin/footprint"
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
    pkill -P "$gp"; kill "$gp"
    echo "FAIL $shape: the guard was still running ${limit_s} s after the EXIT line (stopped by pid $gp)"
    rc=1
  elif grep -q '^watched ' "$scratch/out.txt"; then
    echo "PASS $shape: the guard ended ${t} s after the EXIT line: $(grep '^watched ' "$scratch/out.txt")"
  else
    echo "FAIL $shape: the guard ended without its closing line: $(tr '\n' ' ' < "$scratch/out.txt" | cut -c1-300)"
    rc=1
  fi
  find "$scratch" -delete 2>/dev/null
done
exit $rc
