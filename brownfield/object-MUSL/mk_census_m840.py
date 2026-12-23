"""row 840's backward mutant of dn_census.py: a run past every limit never reads HANG (it reads OTHER). One line changes;
refuses otherwise.  usage (from brownfield/): python3 -I object-MUSL/mk_census_m840.py OUT   (OUT beside dn_census.py)"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
src = open(os.path.join(HERE, 'dn_census.py'), encoding='utf-8').read().split('\n')
old = "        return ('HANG',)"
hits = [i for i, l in enumerate(src) if l == old]
assert len(hits) == 1, hits
src[hits[0]] = "        return ('OTHER', 'timeout', 'mutant M840: never HANG')"
with open(sys.argv[1], 'x', encoding='utf-8') as f:
    f.write('\n'.join(src))
print('M840: line %d mutated' % (hits[0] + 1))
