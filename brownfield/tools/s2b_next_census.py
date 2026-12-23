#!/usr/bin/env python3
"""s2b_next_census.py — STATUS-vir row 582 (SURVEY-S2B-NEXT): the cost shape of each program's CAP-VAR term, against crc32_z's.

usage: python3 tools/s2b_next_census.py <brownfield dir>     (reads object*/*.ll; writes nothing)
For every .ll, T at HEAD in layer mode with --cap-var (capvar=True; the default join) translates the function, and the term is
walked: letOp kinds (the `.m` arithmetic ops are what S2B's SrcInRange stage pays for, one obligation each; crc32_z's stage 2
was the dear one), memory ops (load / store / alloc / free: an alloc or free needs Addendum 7's bump allocator, which crc32_z did not),
`fix` count (the dispatcher's blocks), and cap constants (must be 0 in cap-var mode). A rejection is printed as such.
Row 570's census for crc32_z (108 letOp = 90 .m + 18 load) is the CONTROL: this script must reproduce it on crc32_z.O0.ll.
"""
import collections
import glob
import importlib.util
import os
import sys

bf = sys.argv[1]
spec = importlib.util.spec_from_file_location('T', os.path.join(bf, 'tools/llvm2s1.py'))
T = importlib.util.module_from_spec(spec)
spec.loader.exec_module(T)


def walk(o, acc):
    if isinstance(o, tuple):
        if len(o) >= 2 and o[0] == 'cap' and isinstance(o[1], str):
            acc['capconst'] += 1
        if len(o) == 5 and o[0] == 'letOp':
            k = o[1] if isinstance(o[1], str) else (o[1][0] if isinstance(o[1], tuple) and o[1] else repr(o[1]))
            acc['op:' + str(k)] += 1
            acc['letOp'] += 1
        if len(o) >= 1 and o[0] == 'fix':
            acc['fix'] += 1
        for x in o:
            walk(x, acc)
    elif isinstance(o, list):
        for x in o:
            walk(x, acc)


lls = sorted(glob.glob(os.path.join(bf, 'object*', '*.ll')))
print('population: %d .ll files' % len(lls))
for ll in lls:
    tag = os.path.relpath(ll, bf)
    try:
        prog = T.translate(open(ll).read(), layer=True, capvar=True)[0]
    except Exception as e:
        print('%-42s REJECTED %s' % (tag, str(e)[:60]))
        continue
    acc = collections.Counter()
    walk(prog, acc)
    ops = ' '.join('%s=%d' % (k[3:], v) for k, v in sorted(acc.items()) if k.startswith('op:'))
    print('%-42s letOp=%-4d fix=%-3d capconst=%d  %s' % (tag, acc['letOp'], acc['fix'], acc['capconst'], ops))
