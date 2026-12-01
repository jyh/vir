#!/usr/bin/env python3
"""capvar_check.py — STATUS-vir row 564 (PREDICTIONS-T-CAPVAR TC3): T's --cap-var, checked structurally on every .ll in object*/.

usage: python3 -I tools/capvar_check.py      (run from brownfield/; rc 0 iff every case holds AND the control fires)
For each .ll T accepts in layer mode (no-default off/on, movechk-join off/on), with P = the default program and C = the --cap-var one:
  (1) C has 0 cap constants and 0 memory ops whose cap operand is not a variable;
  (2) letE(C) - letE(P) = memops(P), one inserted letE per memory op;
  (3) strip(C) == P, where strip removes each inserted `letE (ret X) cv_k (letOp op [var cv_k, ...] ...)` (putting X back as the
      operand) and reads each `var CAP_n` back as `cap ARG_n`.
The CONTROL: on crc32_z (layer, no-default), the first inserted letE's bound operand is replaced by `int 0`; (3) must then FAIL.
"""
import glob
import importlib.util
import os
import sys

spec = importlib.util.spec_from_file_location('T', os.path.join('tools', 'llvm2s1.py'))
T = importlib.util.module_from_spec(spec)
spec.loader.exec_module(T)


def count(o, acc):
    if isinstance(o, tuple):
        if len(o) >= 2 and o[0] == 'cap' and isinstance(o[1], str):
            acc['capconst'] += 1
        if len(o) == 5 and o[0] == 'letOp' and o[1] in ('load', 'store', 'free'):
            acc['memops'] += 1
            if not (isinstance(o[2][0], tuple) and o[2][0][0] == 'var'):
                acc['nonvar'] += 1
        if len(o) == 4 and o[0] == 'letE':
            acc['letE'] += 1
        for x in o:
            count(x, acc)
    elif isinstance(o, list):
        for x in o:
            count(x, acc)
    return acc


def strip(o):
    if isinstance(o, tuple):
        if (len(o) == 4 and o[0] == 'letE' and isinstance(o[2], str) and o[2].startswith('cv') and o[1][0] == 'ret'
                and o[3][0] == 'letOp' and o[3][2][:1] == [('var', o[2])]):
            lo = o[3]
            return ('letOp', lo[1], [strip(o[1][1])] + [strip(a) for a in lo[2][1:]], lo[3], strip(lo[4]))
        if len(o) == 2 and o[0] == 'var' and isinstance(o[1], str) and o[1].startswith('CAP_'):
            return ('cap', 'ARG_' + o[1][4:])
        return tuple(strip(x) for x in o)
    if isinstance(o, list):
        return [strip(x) for x in o]
    return o


def first_cv_to_zero(o, done):
    if isinstance(o, tuple):
        if not done[0] and len(o) == 4 and o[0] == 'letE' and isinstance(o[2], str) and o[2].startswith('cv'):
            done[0] = True
            return ('letE', ('ret', ('int', 0)), o[2], o[3])
        return tuple(first_cv_to_zero(x, done) for x in o)
    if isinstance(o, list):
        return [first_cv_to_zero(x, done) for x in o]
    return o


def main():
    lls = sorted(glob.glob(os.path.join('object*', '*.ll')))
    cases = ok = rej = 0
    tot_mem = tot_add = 0
    bad = []
    for ll in lls:
        src = open(ll).read()
        for nd in (False, True):
            for mj in (False, True):
                try:
                    p = T.translate(src, layer=True, nodefault=nd, movechk_join=mj)[0]
                except T.Reject:
                    rej += 1
                    continue
                c = T.translate(src, layer=True, nodefault=nd, movechk_join=mj, capvar=True)[0]
                cases += 1
                ap = count(p, {'capconst': 0, 'nonvar': 0, 'memops': 0, 'letE': 0})
                ac = count(c, {'capconst': 0, 'nonvar': 0, 'memops': 0, 'letE': 0})
                tot_mem += ap['memops']
                tot_add += ac['letE'] - ap['letE']
                good = (ac['capconst'] == 0 and ac['nonvar'] == 0 and ac['letE'] - ap['letE'] == ap['memops']
                        and ac['memops'] == ap['memops'] and strip(c) == p)
                ok += good
                if not good:
                    bad.append((ll, nd, mj, ap, ac, strip(c) == p))
    print('population: %d .ll files; %d layer cases accepted, %d rejected by the default T (capvar is not attempted on those)' % (len(lls), cases, rej))
    print('memops in all: %d; letE inserted in all: %d' % (tot_mem, tot_add))
    print('cases holding (1)-(3): %d of %d' % (ok, cases))
    for b in bad[:5]:
        print('  FAIL', b)
    src = open(os.path.join('object-CRC32', 'crc32_z.O0.ll')).read()
    p = T.translate(src, layer=True, nodefault=True)[0]
    c = T.translate(src, layer=True, nodefault=True, capvar=True)[0]
    m = first_cv_to_zero(c, [False])
    fired = strip(m) != p
    print('CONTROL (crc32_z, the first inserted letE bound to int 0): strip(mutant) == P is %s -> the check %s' % (
        not fired, 'FIRES (red, as it must)' if fired else 'DID NOT FIRE'))
    return 0 if (ok == cases and fired) else 1


if __name__ == '__main__':
    sys.exit(main())
