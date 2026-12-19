#!/bin/bash
# s4-deflate-at.sh NAME WORK: the DEFLATE theorem at the test's addresses and the start-image check (PREDICTIONS-S4-DEFLATE-AT.md);
# everything the results page claims of them but the Lean controls (reds_at.py WORK DM). K7 = the built k7/ project of a checkout of this
# repository; SALTBUILD = the build wrapper. Log logs/NAME.log, never overwritten. WORK gets about 150 MB; the C runs hold 2.2 GB.
set -euo pipefail
name=$1; work=$2; here=$(cd "$(dirname "$0")" && pwd); cd "$here"
: "${K7:?}"
mkdir -p "$work"; work=$(cd "$work" && pwd)
python3 ../deflate/corpus/gen_corpus.py --check ../deflate/corpus/data      # a fresh clone lacks the 250 mutated streams: this writes them
python3 start_image.py jobs "$work/jobs.tsv"
S4_LEAN=DeflateAt.lean S4_JOBS="$work/jobs.tsv" ./emit.sh "$name" "$here/lengths.tsv" "$work/lean.tsv"
python3 layout_at.py run.c "logs/$name.log" | tail -1
python3 - "logs/$name.log" <<'E'
import re, sys
log = open(sys.argv[1], encoding='utf-8').read()
want = re.findall(r'^#print axioms (\S+)', open('DeflateAt.lean', encoding='utf-8').read(), flags=re.M)
got = {n: set(filter(None, re.split(r',\s*', a))) for n, a in re.findall(r"^'(\S+)' depends on axioms: \[([^\]]*)\]", log, flags=re.M)}
got.update({n: set() for n in re.findall(r"^'(\S+)' does not depend on any axioms", log, flags=re.M)})
ok = {'propext', 'Classical.choice', 'Quot.sound'}
assert len(want) == len(set(want)) and set(want) == set(got), set(want) ^ set(got)
bad = {n: a - ok for n, a in got.items() if a - ok}
assert not bad, bad
assert 'S4-DAT-IMAGE runs 626 below-2^32 626 ' in log
lens = [int(l.split('\t')[1]) for l in open('lengths.tsv')]
assert 1 <= min(lens) and max(lens) <= 15, (min(lens), max(lens))
print(f'S4-DAT-AXIOMS {len(got)} theorems, none outside propext, Classical.choice, Quot.sound; {len(lens)} lengths, {min(lens)} to {max(lens)}')
E
python3 start_image.py check "$work/jobs.tsv" "$work/lean.tsv" "logs/$name.log" "$work/c" &
check=$!                                             # the eight controls need only the first job, so they run beside it
head -1 "$work/jobs.tsv" > "$work/one.tsv"
awk '/^J\t/ { n++ } n < 2' "$work/lean.tsv" > "$work/one.lean"
rc=0; python3 start_image.py reds "$work/one.tsv" "$work/one.lean" "logs/$name.log" "$work/reds" || rc=1
wait "$check" || rc=1
[ "$rc" = 0 ] && echo "S4-DEFLATE-AT-END $name ok"
exit "$rc"
