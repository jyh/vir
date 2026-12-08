#!/bin/bash
# mutants_950.sh SCRATCH — row 950's eight mutants of stamp_census.py (PREDICTIONS-STAMPS-950 ST10).
# Each mutant is one sed line; it must change exactly one line of the tool, or the run says NO-APPLY and counts as a failure.
# Each mutant's selftest is run and its FAIL arms printed; the prediction names the arms each must fail.
set -u
SCRATCH=${1:?usage: mutants_950.sh SCRATCH_DIR}
HERE=$(cd "$(dirname "$0")/.." && pwd)
TOOL=$HERE/stamp_census.py
[ -f "$TOOL" ] || { echo "no tool at stamp_census.py"; exit 2; }
mkdir -p "$SCRATCH"
bad=0
while IFS='|' read -r name expect sedexpr; do
  [ -z "$name" ] && continue
  m=$SCRATCH/m_$name.py
  sed -e "$sedexpr" "$TOOL" > "$m"
  nd=$(diff "$TOOL" "$m" | grep -c '^<')
  if [ "$nd" != 1 ]; then
    echo "MUTANT $name NO-APPLY (lines changed: $nd)"; bad=$((bad+1)); continue
  fi
  out=$(python3 "$m" --selftest 2>&1); rc=$?
  fails=$(printf '%s\n' "$out" | awk -F'\t' '$1 ~ /^ARM / && $NF == "FAIL" {sub(/^ARM /, "", $1); printf "%s%s", sep, $1; sep=","}')
  [ -z "$fails" ] && fails=none
  verdict=MISS; [ "$fails" = "$expect" ] && verdict=AS-PREDICTED
  [ "$verdict" = MISS ] && bad=$((bad+1))
  echo "MUTANT $name rc=$rc fails=$fails predicted=$expect $verdict"
done <<'EOF'
nodecade|A1|s/(\[0-9x\])(?::/([0-9])(?::/
latest|A2|s/return (mt \* 10 + (0 if mu == 'x' else int(mu)), int(ss) if ss else 0)/return (mt * 10 + (9 if mu == 'x' else int(mu)), int(ss) if ss else 59)/
authorbound|A3|s/                if r > c_ts:/                if r > a_ts:/
nodate|A4|s/                d = nearest_date(line, s, e)/                d = None/
nodst|A6|s/^ZONE = ZoneInfo('America\/Los_Angeles')/ZONE = timezone(timedelta(hours=-8))/
noaxis2|A8|s/                a2 = pickaxe(repo, rev, path, ctx)/                a2 = None/
noguard|A7,A12|s/        if not guard_ok(line, s):/        if False:/
noutc|A11|s/(PST|PDT|UTC|Z|\[+-\]/(PST|PDT|[+-]/
noplus|A12|s/^GUARD = set('0123456789:.-_\/+')/GUARD = set('0123456789:.-_\/')/
EOF
# noplus and A12 were added after the pin (the '+' guard); with A12 present, noguard also fails A12.
echo "MUTANTS as predicted: $((9-bad)) of 9"
[ "$bad" = 0 ]
