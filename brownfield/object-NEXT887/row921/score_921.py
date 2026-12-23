#!/usr/bin/env python3
"""score_921.py — STATUS-vir row 921: score PREDICTIONS-CHAIN-LOGS-921's TW1-TW7, TW9 and TW10 from a run_921 output directory
and the stored files (object-NEXT887/row920/, row921/red/). TW8 is the three stored runs regenerating, read by their own
diff -r (RESULTS-CHAIN-LOGS-921). Every expected value below is a figure the pin states; none is read from the run.

usage (from brownfield/): python3 -I object-NEXT887/row921/score_921.py OUTDIR     (rc 0 iff every scored prediction HOLDS)"""
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
OBJ = os.path.dirname(HERE)
STORED920 = os.path.join(OBJ, 'row920', 'chain-logs-920.out')   # plants_921.py points these two at planted copies
RED = os.path.join(HERE, 'red')

G_MEM = 'G_mem, the generic memory composition / G_mem'
OUT = 'hardened _out twins / '
TW3 = [('c-ares 1.11.0 writer (row 803)', 3, '771..773'), ('c-ares 1.12.0 writer (row 804)', 2, '774..775'),
       ('sudo p1 and B1 (row 804)', 8, '776..783'), ('strlcpy and D6 (row 804)', 4, '784..787'),
       ('the six grounded (row 810)', 1, '868'), ('m2 (row 812)', 2, '874..875'), ('sum_copy (row 813)', 8, '876..883')]
TW5 = {'x86 TOP': 2, 'x86 S12': 4, 'x86 S3': 40, 'X1/X2': 7, 'size + witness': 24, 'main': 3}
TW5_NONE = [855, 870, 871]
TW6_OWNER = dict([(769, G_MEM), (770, G_MEM)] + [(n, OUT + TW3[0][0]) for n in range(771, 774)] +
                 [(n, OUT + TW3[1][0]) for n in range(774, 776)] + [(n, OUT + TW3[2][0]) for n in range(776, 784)] +
                 [(n, OUT + TW3[3][0]) for n in range(784, 788)] + [(868, OUT + TW3[4][0])])
PLAIN_ROWS = '517 1 · 518 1 · 520 2 · 521 3 · 526 1 · 527 2 · 579 2 · 580 1 · 583 4 · 585 1 · 586 1 · 588 1 · 596 1 · 600 1 · ' \
             '607 1 · 705 3 · 722 6'
TWO_LABELS = ['cares_fixed_x86j_out', 'cares_p1_x86j_out', 'strlcpy_x86j_out', 'unesc_b1_x86j_out', 'unesc_p1_x86j_out',
              'unesc_x86j_out']
OUT_ONLY = ['sumcopy_x86j_out', 'unesc_m2_x86j_out']


def sections(lines):
    """[(header, [body lines])] for each `== ` section, up to the LIMITS line (which ends the last section)"""
    out = []
    for l in lines:
        if l.startswith('LIMITS'):
            break
        if l.startswith('== '):
            out.append((l, []))
        else:
            out[-1][1].append(l)
    return out


def main(outdir):
    verdict = {}
    read = lambda p: open(p, encoding='utf-8').read().splitlines()
    full = read(os.path.join(outdir, 'chain-logs-921.out'))
    secs = sections(full)
    heads = [h for h, _ in secs]
    # TW1
    verdict['TW1'] = not any(l.startswith('REFUSED') for l in full) and len(heads) == 16
    g = [s for s in secs if s[0].startswith('== G_mem')]
    o = [s for s in secs if s[0].startswith('== hardened _out twins')]
    # TW2
    verdict['TW2'] = (len(g) == 1 and g[0][0].endswith('(2 numbers), 2 attributed, 0 UNCITED, 0 ABSENT') and
                      [l.split() for l in g[0][1]] == [['G_mem', '2', '769..770']])
    # TW3, TW4, TW5
    body = o[0][1] if len(o) == 1 else []
    stages = [l for l in body if not l.lstrip().startswith(('UNCITED', 'ABSENT'))]
    got3 = [(m.group(1), int(m.group(2)), m.group(3)) for m in (re.match(r'^  (.*?) +(\d+)  (.*)$', l) for l in stages) if m]
    got3 = got3 if len(got3) == len(stages) else None
    verdict['TW3'] = got3 == TW3 and sum(n for _, n, _ in TW3) == 28
    absent = [l.strip() for l in body if l.lstrip().startswith('ABSENT')]
    verdict['TW4'] = (len(o) == 1 and o[0][0].endswith('(113 numbers), 28 attributed, 83 UNCITED, 2 ABSENT') and
                      absent == ['ABSENT  bf-797  (no log; cited by no chain file)',
                                 'ABSENT  bf-799  (no log; cited by no chain file)'])
    unc = [l for l in body if l.lstrip().startswith('UNCITED')]
    per = {}
    none = []
    for l in unc:
        m = re.search(r'OWNED BY c-ares whole / (.*)$', l)
        if m:
            per[m.group(1)] = per.get(m.group(1), 0) + 1
        elif 'OWNED BY' not in l:
            none.append(int(re.search(r'bf-(\d+)', l).group(1)))
    verdict['TW5'] = len(unc) == 83 and per == TW5 and none == TW5_NONE
    # TW6: the first fourteen sections and LIMITS against row 920's stored output, line by line
    old = read(STORED920)
    cut = [i for i, l in enumerate(full) if l.startswith('== G_mem')][0]
    lim = [i for i, l in enumerate(full) if l.startswith('LIMITS')][0]
    new = full[:cut] + full[lim:]
    diffs = [(a, b) for a, b in zip(old, new) if a != b]
    ok6 = len(old) == len(new) and len(diffs) == 20
    for a, b in diffs:
        n = int(re.search(r'bf-(\d+)', a).group(1))
        ok6 = ok6 and a.lstrip().startswith('UNCITED') and b == a + '  OWNED BY ' + TW6_OWNER.get(n, '?')
    cw = [l for l in full if l.startswith('== c-ares whole')]
    verdict['TW6'] = ok6 and len(cw) == 1 and cw[0].endswith('146 attributed, 28 UNCITED, 4 ABSENT') and \
        sorted(TW6_OWNER) == sorted(int(re.search(r'bf-(\d+)', a).group(1)) for a, _ in diffs)
    # TW7: the RED diffs stored at c9b99b4d
    red = {k: read(os.path.join(RED, 'diff-%s.txt' % k)) for k in ('917', '918', '920')}
    lt = {k: [l for l in v if l.startswith('<')] for k, v in red.items()}
    uncited20 = lambda ls: len(ls) == 20 and all(l.startswith('<   UNCITED bf-') for l in ls)
    verdict['TW7'] = (uncited20(lt['917']) and uncited20(lt['918']) and lt['917'] == lt['918'] and len(lt['920']) == 30 and
                      uncited20(lt['920'][:20]) and lt['920'][:20] == lt['917'] and
                      not [l for l in red['917'] + red['918'] if l.startswith('diff -r') and 'chain-logs' not in l] and
                      [l.split()[2] for l in red['920'] if l.startswith('diff -r')] ==
                      ['stored-920/chain-logs-920.out', 'stored-920/headline-rows.out'])
    # TW9
    hr = read(os.path.join(outdir, 'headline-rows.out'))
    lab = {l.split()[1]: l.split('  ')[-1].strip() for l in hr if l.startswith(('PLAIN ', 'HARDENED '))}
    verdict['TW9'] = (('POPULATION 74 theorems (HEADLINES-BROWNFIELD-X86.tsv + HEADLINES-BROWNFIELD-X86-HARDENED.tsv); '
                       'MEASURED 42; UNMEASURED 32') in hr and 'UNMEASURED by adding row: ' + PLAIN_ROWS in hr and
                      all(lab.get(t) == 'MEASURED BY c-ares whole; hardened _out twins' for t in TWO_LABELS) and
                      all(lab.get(t) == 'MEASURED BY hardened _out twins' for t in OUT_ONLY) and
                      not any('G_mem' in v for v in lab.values()) and
                      sum(1 for l in hr if l.startswith('PLAIN ') and l.rstrip().endswith('UNMEASURED')) == 32)
    # TW10
    one = lambda f: read(os.path.join(outdir, f))
    verdict['TW10'] = (one('chain-logs-selftest.out') == ['SELFTEST PASS: 5 of 5 arms'] and
                       one('headline-rows-selftest.out') == ['SELFTEST PASS: 3 of 3 arms'] and
                       one('row920-mutants.out')[-1] == 'row920_mutants: 1 of 1 red exactly their named arms')
    for k in ('TW1', 'TW2', 'TW3', 'TW4', 'TW5', 'TW6', 'TW7', 'TW9', 'TW10'):
        print('%-5s %s' % (k, 'HOLDS' if verdict[k] else 'FALSE'))
    bad = [k for k, v in verdict.items() if not v]
    print('score_921: %d of %d scored predictions HOLD (TW8 is read by the stored runs\' own diff -r)' % (
        len(verdict) - len(bad), len(verdict)))
    return 0 if not bad else 1


if __name__ == '__main__':
    if len(sys.argv) != 2 or not os.path.isdir(sys.argv[1]):
        print('usage: score_921.py OUTDIR')
        sys.exit(2)
    sys.exit(main(sys.argv[1]))
