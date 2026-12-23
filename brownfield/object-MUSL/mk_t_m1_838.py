"""mutant M1 of T (row 838 control): the non-join, non-tag movechk probe loads at o' instead of o' - 1 (C's one-past-the-end
pointer then faults). Exactly one line changes; refuses otherwise.  usage: python3 -I mk_m1.py T.py OUT.py"""
import sys

src = open(sys.argv[1], encoding='utf-8').read().split('\n')
want_next = "                                 'mc%d_%s' % (i, lab.replace('.', '_')), rest))"
old = "                                ('letOp', 'load', [st['cap'][pv[1]], ('prim', 'sub', [o2, ('int', 1)])],"
hits = [i for i, l in enumerate(src) if l == old and i + 1 < len(src) and src[i + 1] == want_next]
assert len(hits) == 1, hits
i = hits[0]
src[i] = "                                ('letOp', 'load', [st['cap'][pv[1]], o2],"
with open(sys.argv[2], 'x', encoding='utf-8') as f:
    f.write('\n'.join(src))
print('M1: line %d mutated' % (i + 1))
