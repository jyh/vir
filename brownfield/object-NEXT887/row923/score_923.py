#!/usr/bin/env python3
"""score_923.py — STATUS-vir row 923 part (b1): score PREDICTIONS-CHAIN-LOGS-923's CR1-CR7, CR9 and CR10 from a run_923 output
directory and row 922's stored outputs. CR8 is the five stored runs regenerating, read by their own diff -r
(RESULTS-CHAIN-LOGS-923). Every EXPECTED value below is a figure the pin states (2bf94a66); none is read from the run.

Stage lines are read by chain_logs' fixed columns (`  %-40s %3d  %s`), never a regex split (row 922's slip).
RECORDED is the verdict set RESULTS-CHAIN-LOGS-923 states (written after the first run): rc 0 iff the run reproduces it.

usage (from brownfield/): python3 -I object-NEXT887/row923/score_923.py OUTDIR"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
OBJ = os.path.dirname(HERE)
STORED922 = os.path.join(OBJ, 'row922')   # plants_923.py points this at a planted copy

TITLE = 'crc32 S2B and its infrastructure (rows 562-580)'
TAIL = '(57 numbers), 57 attributed, 0 UNCITED, 0 ABSENT'
# the pin's table, S1-S17: (stage, count, runs)
STAGES = [
    ('PX: the x86 price (row 562)', 1, '198'), ('census (row 563)', 0, ''), ('T --cap-var (row 564)', 1, '199'),
    ('CV safety (row 565)', 3, '200..202'), ('CV value (row 567)', 1, '203'), ('TypingB probe (row 568)', 2, '204..205'),
    ('the B chain (row 569)', 1, '206'), ('1: typed (row 570)', 1, '207'), ('2: statics (row 571)', 2, '208..209'),
    ('2: transfer (row 572)', 2, '210..211'),
    ('env + generic stage 3 (row 573)', 6, '212, 214, 217, 232, 241, 243'),
    ("srcInRange over eCv' (row 574)", 26, '213, 215..216, 218..231, 233..240, 242'),
    ('inst (row 575)', 2, '244..245'),
    ('the thin B chain (row 578)', 3, '246..248'), ('compile_x86 (row 579)', 3, '249, 251..252'),
    ('repoint (row 580 a)', 1, '250'), ('crc32_x86 (row 580 b)', 2, '253..254')]
CR4_SUM = 34   # bf-212..245
CR6_SUM = 51   # SURVEY-S2B-NEXT: 51 builds for rows 568-580 (S6..S17)
NEW_LABELS = {'compile_x86': TITLE.split(' (')[0], 'compile_x86_proved': TITLE.split(' (')[0],
              'crc32_x86': TITLE.split(' (')[0]}
POP = ('POPULATION 74 theorems (HEADLINES-BROWNFIELD-X86.tsv + HEADLINES-BROWNFIELD-X86-HARDENED.tsv); MEASURED 55; '
       'UNMEASURED 19')
BYROW = 'UNMEASURED by adding row: 517 1 · 518 1 · 520 2 · 521 3 · 526 1 · 527 2 · 705 3 · 722 6'
RECORDED = {'CR1': 'HOLDS', 'CR2': 'FALSE', 'CR3': 'HOLDS', 'CR4': 'FALSE', 'CR5': 'HOLDS', 'CR6': 'FALSE',
            'CR7': 'HOLDS', 'CR9': 'HOLDS', 'CR10': 'HOLDS'}


def sections(lines):
    out = []
    for l in lines:
        if l.startswith('LIMITS'):
            break
        if l.startswith('== '):
            out.append((l, []))
        elif out:
            out[-1][1].append(l)
    return out


def stage_lines(body):
    lines = [l for l in body if not l.lstrip().startswith(('UNCITED', 'ABSENT'))]
    got = [(l[2:42].rstrip(), int(l[43:46]), l[48:]) for l in lines
           if len(l) >= 48 and l[42] == ' ' and l[43:46].strip().isdigit() and l[46:48] == '  ']
    return got if len(got) == len(lines) else None


def main(outdir):
    read = lambda p: open(p, encoding='utf-8').read().splitlines()
    full = read(os.path.join(outdir, 'chain-logs-923.out'))
    secs = sections(full)
    v = {}
    v['CR1'] = 'HOLDS' if not any(l.startswith('REFUSED') for l in full) and len(secs) == 23 else 'FALSE'
    s = [x for x in secs if x[0].startswith('== ' + TITLE + ':')]
    got = stage_lines(s[0][1]) if len(s) == 1 else None
    if got is None or len(got) != len(STAGES):
        for k in ('CR2', 'CR3', 'CR4', 'CR5', 'CR6'):
            v[k] = 'FALSE'
    else:
        v['CR2'] = 'HOLDS' if s[0][0].endswith(TAIL) else 'FALSE'
        v['CR3'] = 'HOLDS' if got[:10] == STAGES[:10] else 'FALSE'
        v['CR4'] = ('HOLDS' if got[10:13] == STAGES[10:13] else
                    'PART FALSE' if [g[0] for g in got[10:13]] == [t[0] for t in STAGES[10:13]] and
                    sum(g[1] for g in got[10:13]) == CR4_SUM else 'FALSE')
        v['CR5'] = 'HOLDS' if got[13:] == STAGES[13:] else 'FALSE'
        v['CR6'] = 'HOLDS' if sum(g[1] for g in got[5:]) == CR6_SUM else 'FALSE'
    # CR7: the first twenty-two sections and LIMITS byte-identical to row 922's stored output
    cut = [i for i, l in enumerate(full) if l.startswith('== ' + TITLE)]
    lim = [i for i, l in enumerate(full) if l.startswith('LIMITS')]
    old = full[:cut[0]] + full[lim[0]:] if cut and lim else None
    v['CR7'] = 'HOLDS' if old == read(os.path.join(STORED922, 'chain-logs-922.out')) else 'FALSE'
    # CR9: the population; every line but the three labels, POPULATION and by-row equal to row 922's
    hr = read(os.path.join(outdir, 'headline-rows.out'))
    hr0 = read(os.path.join(STORED922, 'headline-rows.out'))
    lab = {l.split()[1]: l.split('  ')[-1].strip() for l in hr if l.startswith(('PLAIN ', 'HARDENED '))}
    moved = [(a, b) for a, b in zip(hr0, hr) if a != b]
    v['CR9'] = 'HOLDS' if (POP in hr and BYROW in hr and len(hr) == len(hr0) and len(moved) == len(NEW_LABELS) + 2 and
                           all(lab.get(t) == 'MEASURED BY ' + c for t, c in NEW_LABELS.items()) and
                           all(a.rstrip().endswith('UNMEASURED') for a, b in moved if a.startswith('PLAIN '))) else 'FALSE'
    one = lambda f: read(os.path.join(outdir, f))
    v['CR10'] = 'HOLDS' if (one('chain-logs-selftest.out') == ['SELFTEST PASS: 5 of 5 arms'] and
                            one('headline-rows-selftest.out') == ['SELFTEST PASS: 3 of 3 arms'] and
                            one('row920-mutants.out')[-1] == 'row920_mutants: 1 of 1 red exactly their named arms') else 'FALSE'
    for k in RECORDED:
        print('%-5s %s' % (k, v[k]))
    held = sum(1 for k in RECORDED if v[k] == 'HOLDS')
    print('score_923: %d of %d scored predictions HOLD; not HOLDS: %s (CR8 is read by the stored runs\' own diff -r)' % (
        held, len(RECORDED), ' '.join('%s %s' % (k, v[k]) for k in RECORDED if v[k] != 'HOLDS') or 'none'))
    same = all(v[k] == RECORDED[k] for k in RECORDED)
    print('score_923: the run %s the recorded verdicts' % ('REPRODUCES' if same else 'DOES NOT REPRODUCE'))
    return 0 if same else 1


if __name__ == '__main__':
    if len(sys.argv) != 2 or not os.path.isdir(sys.argv[1]):
        print('usage: score_923.py OUTDIR')
        sys.exit(2)
    sys.exit(main(sys.argv[1]))
