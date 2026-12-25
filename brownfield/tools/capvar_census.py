#!/usr/bin/env python3
"""Row 564 census (before any T change): for every .ll in brownfield's object*/ dirs, T at HEAD in layer mode (with and without
--no-default, with and without --movechk-join), count (a) cap CONSTANTS ('cap', str) anywhere in the program, (b) memory ops
(load/store/free) whose cap operand is NOT a ('var', _), (c) memory ops in all. Rejections are printed as such.
usage: python3 capvar_census.py <brownfield dir>"""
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
        if len(o) == 5 and o[0] == 'letOp' and o[1] in ('load', 'store', 'free'):
            acc['memops'] += 1
            if not (isinstance(o[2][0], tuple) and o[2][0][0] == 'var'):
                acc['nonvar'] += 1
        for x in o:
            walk(x, acc)
    elif isinstance(o, list):
        for x in o:
            walk(x, acc)


lls = sorted(glob.glob(os.path.join(bf, 'object*', '*.ll')))
print('population: %d .ll files' % len(lls))
for ll in lls:
    src = open(ll).read()
    for nd in (False, True):
        for mj in (False, True):
            tag = '%s nodefault=%d join=%d' % (os.path.relpath(ll, bf), nd, mj)
            try:
                prog = T.translate(src, layer=True, nodefault=nd, movechk_join=mj)[0]
            except Exception as e:
                print('%s REJECTED %s' % (tag, str(e)[:70]))
                continue
            acc = {'capconst': 0, 'nonvar': 0, 'memops': 0}
            walk(prog, acc)
            print('%s capconst=%d nonvar=%d memops=%d' % (tag, acc['capconst'], acc['nonvar'], acc['memops']))
