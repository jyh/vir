#!/usr/bin/env python3
"""plants_928.py — STATUS-vir row 928: every verdict score_928 derives can FAIL. Each plant alters ONE file's text in memory
(named by its whole path, never a suffix: row 926's P8 matched two files) and must flip exactly the verdicts it names. A plant
on OUT's census-928.out also flips LT9 (it compares that file with the stored one), and says so.

usage (from brownfield/): python3 -I -B object-NEXT887/row928/plants_928.py OUT   (rc 0 iff every plant flips exactly its own)"""
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.dont_write_bytecode = True
import score_928 as S  # noqa: E402

BEFORE = ('5', '7', '26', '350', '356', '357', '383', '384', '385', '389')


def drop(pred):
    return lambda t: ''.join(l for l in t.splitlines(True) if not pred(l))


def sub(pat, rep, count=0):
    return lambda t: re.sub(pat, rep, t, count=count, flags=re.M)


def plants(out):
    cen, l31, l26 = os.path.join(out, 'census-928.out'), os.path.join(out, 'late-31.out'), os.path.join(out, 'late-26.out')
    regen, first = os.path.join(HERE, 'regen-928.out'), os.path.join(HERE, 'red', 'regen-928-first.out')
    return [
        ('P1 bf-86 cited nowhere', cen, drop(lambda l: l.startswith('  bf-86 ')), {'CS1', 'LT9'}),
        ('P2 bf-304 at stage 4 by a body line', cen,
         sub(r'^(  bf-304  chain 20 \(adler plain S2B\) / )3  RESULTS-ADLER-SRC\.md:49  \[add-section\]',
             r'\g<1>4  RESULTS-ADLER-X86.md:1  [body]'), {'CS2', 'LT9'}),
        ('P3 a population of 2', cen, sub(r'== population: 16 distinct', '== population: 2 distinct'), {'CS3', 'LT9'}),
        ('P4 bf-5 cited by Next labels only', cen, sub(r'^(  bf-5  .*)\[(body|add-section)\]', r'\1[next-label]'),
         {'CS4', 'LT9'}),
        ('P5 no number cited by two chains', cen, sub(r'cited by two or more chains: 1: .*$', 'cited by two or more chains: 0'),
         {'CS5', 'LT9'}),
        ('P6 no chain cites another span', cen, sub(r'(bf-\d+\.\.\d+ +)\d+( · )', r'\g<1>0\2'), {'CS6', 'LT9'}),
        ('P7 the census exits 1', cen, sub(r'^census_928: rc 0$', 'census_928: rc 1'), {'CS7', 'LT9'}),
        ('P8 no number before a span start', cen, drop(lambda l: any(l.startswith('  bf-%s ' % n) for n in BEFORE)),
         {'D1', 'LT9'}),
        ('P9 adler\'s header unmoved', l31, sub(r'span bf-282\.\.bf-298 \(17 numbers\), 18 attributed',
                                                'span bf-282..bf-298 (17 numbers), 17 attributed'), {'LT1'}),
        ('P10 an UNDECLARED number', l31, sub(r'not in LATE\): none$', 'not in LATE): adler plain S2B: 305'), {'LT1', 'LT2'}),
        ('P11 a LIMIT miscounted at 26', l26, sub(r'8 numbers a LIMIT in 4 chains', '9 numbers a LIMIT in 4 chains'), {'LT3'}),
        ('P12 the tier-2 total unmoved', os.path.join(out, 'late-tiers-31.out'),
         sub(r'42 logs in 7 chains', '36 logs in 5 chains'), {'LT4'}),
        ('P13 a refusal that exits 0', os.path.join(out, 'refusals-928.out'), sub(r'^\[--late 26\] rc=5$', '[--late 26] rc=0'),
         {'LT5'}),
        ('P14 the selftest fails an arm', os.path.join(out, 'chain-logs-selftest.out'),
         sub(r'5 of 5 arms', '4 of 5 arms'), {"LT6'"}),
        ('P15 N1 not as named', os.path.join(out, 'mutants-928.out'),
         sub(r'^(chain_logs\.py  N1 .*)RED as named$', r'\1NOT AS NAMED'), {'LT7', "LT7'"}),
        ('P16 run_924 exits 1', regen, sub(r'^run_924 \(against row924\): rc=0 ', 'run_924 (against row924): rc=1 '), {"LT8'"}),
        ('P17 the first regen clean', first, lambda t: S.rd(regen), {'LT8'}),
        ('P18 the census rerun gains a line', cen, lambda t: t + '\n', {'LT9'}),
    ]


def main():
    if len(sys.argv) != 2:
        print('usage: plants_928.py OUT')
        return 2
    out = sys.argv[1]
    paths = (os.path.join(HERE, 'regen-928.out'), os.path.join(HERE, 'red', 'regen-928-first.out'))
    base = S.verdicts(out, *paths)
    bad = 0
    if base != S.RECORDED:
        print('plants_928: the unplanted run does not reproduce RECORDED; no plant is read')
        return 1
    orig = S.rd
    for name, path, fn, want in plants(out):
        text = orig(path)
        moved = fn(text)
        S.rd = lambda p, path=path, moved=moved: moved if p == path else orig(p)
        try:
            got = S.verdicts(out, *paths)
        finally:
            S.rd = orig
        flips = {k for k in base if got[k] != base[k]}
        ok = moved != text and flips == want
        bad += not ok
        print('%-40s flips %-22s want %-22s %s' % (name, ','.join(sorted(flips)) or '-', ','.join(sorted(want)),
                                                     'AS NAMED' if ok else 'NOT AS NAMED' + (' (text unchanged)' if moved == text else '')))
    n = len(plants(out))
    print('plants_928: %d of %d plants flip exactly their named verdicts' % (n - bad, n))
    return 0 if not bad else 1


if __name__ == '__main__':
    sys.exit(main())
