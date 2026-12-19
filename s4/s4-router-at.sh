#!/bin/bash
# s4-router-at.sh NAME: the router's theorem at the test's addresses (PREDICTIONS-S4-ROUTER-AT.md), everything the results page claims
# of it but the controls (reds_at.py). K7 = the built k7/ project of a checkout of this repository. Log logs/NAME.log, never overwritten.
set -euo pipefail
name=$1; here=$(cd "$(dirname "$0")" && pwd); cd "$here"
: "${K7:?}"
mkdir -p out
python3 router_worlds.py out/worlds.tsv
# the oracle's definitions are the same text in both files: the block between the marks, line by line, in RouterOracle.lean
awk '/^-- ORACLE-BEGIN/ { on = 1; next } /^-- ORACLE-END/ { on = 0 } on' RouterAt.lean > out/oracle-defs.txt
python3 - <<'E'
a = open('out/oracle-defs.txt', encoding='utf-8').read().strip()
b = open('RouterOracle.lean', encoding='utf-8').read()
blocks = [x for x in a.split('\n\n') if x.strip()]
missing = [x.split('\n')[0] for x in blocks if b.count(x) != 1]
assert len(blocks) == 6 and not missing, (len(blocks), missing)
print(f'S4-AT-ORACLE {len(blocks)} definitions, each the text of RouterOracle.lean')
E
S4_LEAN=RouterAt.lean S4_WORLDS="$here/out/worlds.tsv" ./emit.sh "$name" "$here/lengths-router.tsv" /dev/null
python3 layout_at.py run_router.c "logs/$name.log" | tail -1
python3 - "logs/$name.log" <<'E'
import re, sys
log = open(sys.argv[1], encoding='utf-8').read()
want = re.findall(r'^#print axioms (\S+)', open('RouterAt.lean', encoding='utf-8').read(), flags=re.M)
got = {n: set(filter(None, re.split(r',\s*', a))) for n, a in re.findall(r"^'(\S+)' depends on axioms: \[([^\]]*)\]", log, flags=re.M)}
got.update({n: set() for n in re.findall(r"^'(\S+)' does not depend on any axioms", log, flags=re.M)})
ok = {'propext', 'Classical.choice', 'Quot.sound'}
assert len(want) == len(set(want)) and set(want) == set(got), set(want) ^ set(got)
bad = {n: a - ok for n, a in got.items() if a - ok}
assert not bad, bad
assert 'S4-AT worlds 1165 in-range 1165 want_done 940 want_fault 164 neither 61 sender-topic-in-[0,4) 941 want_done_u 936' in log
# the same counts from the committed table of the test
rows = [l.rstrip('\n').split('\t') for l in open('S4-ROUTER-EXPECTED.tsv', encoding='utf-8')][1:-1]
c = lambda f: sum(1 for r in rows if f(r))
assert (len(rows), c(lambda r: r[2] == 'DONE'), c(lambda r: r[2] == 'FAULT'), c(lambda r: r[2] == 'OVF'), c(lambda r: r[4] == '1'),
        c(lambda r: r[2] == 'DONE' and r[4] == '1')) == (1165, 940, 164, 61, 941, 936)
print(f'S4-AT-AXIOMS {len(got)} theorems, none outside propext, Classical.choice, Quot.sound; counts equal S4-ROUTER-EXPECTED.tsv')
E
echo "S4-ROUTER-AT-END $name ok"
