#!/bin/bash
# plant_950.sh SCRATCH [REV] — PREDICTIONS-STAMPS-950 ST11: the census on the real record, red first on a planted later stamp.
# A no-hardlinks clone of this repo at REV (default ab5ce11b) under a NEW directory in SCRATCH:
#   (1) the census with KNOWN-STAMPS.tsv at REV                       → predicted rc 0
#   (2) one planted commit adds a stamp later than itself to RESULTS-18 → predicted rc 1, the plant named, nothing else new
set -u
SCRATCH=${1:?usage: plant_950.sh SCRATCH [REV]}
REV=${2:-ab5ce11b}
HERE=$(cd "$(dirname "$0")/.." && pwd)
TOP=$(git -C "$HERE" rev-parse --show-toplevel)
mkdir -p "$SCRATCH"
W=$(mktemp -d "$SCRATCH/plant950.XXXXXX")
git clone -q --no-hardlinks "$TOP" "$W/clone" || exit 2
git -C "$W/clone" checkout -q --detach "$REV" || exit 2
python3 "$HERE/stamp_census.py" --repo "$W/clone" --rev HEAD --known "$HERE/KNOWN-STAMPS.tsv" > "$W/clean.out"; rc1=$?
echo "CLEAN rev=$(git -C "$W/clone" rev-parse --short HEAD) rc=$rc1 $(grep '^TOTAL' "$W/clean.out")"
printf '\n## PLANT (row 950): written ~11:3x PST 12-08, after the census\n' >> "$W/clone/RESULTS-18.md"
GIT_AUTHOR_DATE=2026-12-08T10:00:00-08:00 GIT_COMMITTER_DATE=2026-12-08T10:00:00-08:00 \
  git -C "$W/clone" -c user.name=plant -c user.email=plant@example.invalid -c commit.gpgsign=false \
  -c core.hooksPath=/dev/null commit -q -am 'plant' || exit 2
python3 "$HERE/stamp_census.py" --repo "$W/clone" --rev HEAD --known "$HERE/KNOWN-STAMPS.tsv" > "$W/plant.out"; rc2=$?
echo "PLANT rev=$(git -C "$W/clone" rev-parse --short HEAD) rc=$rc2 $(grep '^TOTAL' "$W/plant.out")"
grep -E '^(LATER|AUTHOR-ONLY)' "$W/plant.out" | awk -F'\t' '$NF == "known -"' | sed 's/^/  UNKNOWN /'
ok=0; [ "$rc1" = 0 ] && [ "$rc2" = 1 ] && ok=1
echo "ST11 clean rc=$rc1 (predicted 0) · plant rc=$rc2 (predicted 1) · $([ $ok = 1 ] && echo AS-PREDICTED || echo MISS)"
[ $ok = 1 ]
