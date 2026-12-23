#!/usr/bin/env python3
"""score_922.py — STATUS-vir row 922 part (a): score PREDICTIONS-CHAIN-LOGS-922's CP1-CP8, CP10 and CP11 from a run_922 output
directory and row 921's stored outputs. CP9 is the four stored runs regenerating, read by their own diff -r
(RESULTS-CHAIN-LOGS-922). Every EXPECTED value below is a figure the pin states (f4ed119e); none is read from the run.

A chain prediction has two parts: its TOTAL (the section header: span, attributed, UNCITED, ABSENT) and its STAGES (each stage
line, and for X86Gen each UNCITED line's owner). Both hold: HOLDS; the total alone: PART FALSE; else FALSE.
RECORDED is the verdict set RESULTS-CHAIN-LOGS-922 states (written after the first run): rc 0 iff the run reproduces it.

usage (from brownfield/): python3 -I object-NEXT887/row922/score_922.py OUTDIR"""
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
OBJ = os.path.dirname(HERE)
STORED921 = os.path.join(OBJ, 'row921')   # plants_922.py points this at a planted copy

# (prediction, section title, header tail, [(stage, count, runs)]) — the pin's table, CP2-CP7
CHAINS = [
    ('CP2', 'strlcpy plain S2B (row 585)', '(16 numbers), 16 attributed, 0 UNCITED, 0 ABSENT',
     [('0a', 1, '255'), ('0b', 3, '256..258'), ('1', 1, '259'), ('2', 2, '260..261'), ('3', 7, '262..268'),
      ('4', 2, '269..270')]),
    ('CP3', 'sudo D6 plain S2B (row 586)', '(10 numbers), 10 attributed, 0 UNCITED, 0 ABSENT',
     [('0a', 1, '271'), ('0b', 3, '272..274'), ('1', 1, '275'), ('2', 2, '276..277'), ('3', 1, '278'), ('4', 2, '279..280')]),
    ('CP4', 'X86Gen: G and #stmt_id (row 583)', '(23 numbers), 6 attributed, 17 UNCITED, 0 ABSENT',
     [('step 1', 1, '281'), ('step 1b', 1, '299'), ('step 2', 4, '300..303')]),
    ('CP5', 'adler plain S2B (row 588)', '(17 numbers), 17 attributed, 0 UNCITED, 0 ABSENT',
     [('0a', 1, '282'), ('0b', 7, '283..289'), ('1', 1, '290'), ('2', 2, '291..292'), ('3', 4, '293..296'),
      ('4', 2, '297..298')]),
    ('CP6', 'sum_copy plain S2B (rows 593-599)', '(17 numbers), 17 attributed, 0 UNCITED, 0 ABSENT',
     [('0a', 1, '305'), ('0b', 5, '306, 308..311'), ('1', 1, '307'), ('2', 2, '312..313'), ('AllocLink', 2, '315, 317'),
      ('3', 4, '314, 316, 318..319'), ('4', 2, '320..321')]),
    ('CP7', 'm2 plain S2B, safety and value (rows 600-607)', '(24 numbers), 24 attributed, 0 UNCITED, 0 ABSENT',
     [('0a', 1, '322'), ('0b', 2, '323..324'), ('1', 1, '325'), ('2', 2, '326..327'), ('3', 6, '328..333'),
      ('4', 2, '334..335'), ('value L2', 5, '336..340'), ('value 0b/2/4', 5, '341..345')]),
]
# CP4's owners: each of bf-282..298 OWNED BY adler at its CP5 stage
ADLER_STAGE = {n: s for s, _, r in CHAINS[3][3] for n in
               (range(int(r.split('..')[0]), int(r.split('..')[-1]) + 1))}
NEW_LABELS = {'strlcpy_x86': 'strlcpy plain S2B', 'unesc_x86': 'sudo D6 plain S2B', 'adler_x86': 'adler plain S2B',
              'compile_x86_noovf': 'X86Gen: G and #stmt_id', 'unesc_x86_of_gen': 'X86Gen: G and #stmt_id',
              'crc32_x86_of_gen': 'X86Gen: G and #stmt_id', 'strlcpy_x86_of_gen': 'X86Gen: G and #stmt_id',
              'sumcopy_x86': 'sum_copy plain S2B', 'unesc_m2_x86': 'm2 plain S2B, safety and value',
              'unesc_m2_x86_value': 'm2 plain S2B, safety and value'}
POP = ('POPULATION 74 theorems (HEADLINES-BROWNFIELD-X86.tsv + HEADLINES-BROWNFIELD-X86-HARDENED.tsv); MEASURED 52; '
       'UNMEASURED 22')
BYROW = 'UNMEASURED by adding row: 517 1 · 518 1 · 520 2 · 521 3 · 526 1 · 527 2 · 579 2 · 580 1 · 705 3 · 722 6'
RECORDED = {'CP1': 'HOLDS', 'CP2': 'HOLDS', 'CP3': 'PART FALSE', 'CP4': 'HOLDS', 'CP5': 'HOLDS', 'CP6': 'PART FALSE',
            'CP7': 'HOLDS', 'CP8': 'HOLDS', 'CP10': 'HOLDS', 'CP11': 'HOLDS'}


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


def main(outdir):
    read = lambda p: open(p, encoding='utf-8').read().splitlines()
    full = read(os.path.join(outdir, 'chain-logs-922.out'))
    secs = sections(full)
    v = {}
    v['CP1'] = 'HOLDS' if not any(l.startswith('REFUSED') for l in full) and len(secs) == 22 else 'FALSE'
    for cp, title, tail, stages in CHAINS:
        s = [x for x in secs if x[0].startswith('== ' + title + ':')]
        if len(s) != 1:
            v[cp] = 'FALSE'
            continue
        head, body = s[0]
        total = head.endswith(tail)
        lines = [l for l in body if not l.lstrip().startswith(('UNCITED', 'ABSENT'))]
        # chain_logs prints a stage as '  %-40s %3d  %s': read it by those columns (a regex split read `step 1  ...  1  281` as
        # the stage `step` with count 1, the first run of this scorer)
        got = [(l[2:42].rstrip(), int(l[43:46]), l[48:]) for l in lines
               if len(l) >= 48 and l[42] == ' ' and l[43:46].strip().isdigit() and l[46:48] == '  ']
        ok = len(got) == len(lines) and got == stages
        if cp == 'CP4':
            unc = [l for l in body if l.lstrip().startswith('UNCITED')]
            own = [(int(re.search(r'bf-(\d+)', l).group(1)), l.split('  OWNED BY ')[-1] if 'OWNED BY' in l else None)
                   for l in unc]
            ok = ok and own == [(n, 'adler plain S2B / ' + ADLER_STAGE[n]) for n in range(282, 299)]
        v[cp] = 'HOLDS' if total and ok else 'PART FALSE' if total else 'FALSE'
    # CP8: the first sixteen sections and LIMITS byte-identical to row 921's stored output
    cut = [i for i, l in enumerate(full) if l.startswith('== strlcpy plain S2B')]
    lim = [i for i, l in enumerate(full) if l.startswith('LIMITS')]
    old = full[:cut[0]] + full[lim[0]:] if cut and lim else None
    v['CP8'] = 'HOLDS' if old == read(os.path.join(STORED921, 'chain-logs-921.out')) else 'FALSE'
    # CP10: the population, and every line but the ten labels, POPULATION and by-row equal to row 921's
    hr = read(os.path.join(outdir, 'headline-rows.out'))
    hr0 = read(os.path.join(STORED921, 'headline-rows.out'))
    lab = {l.split()[1]: l.split('  ')[-1].strip() for l in hr if l.startswith(('PLAIN ', 'HARDENED '))}
    moved = [(a, b) for a, b in zip(hr0, hr) if a != b]
    exp_moved = len(NEW_LABELS) + 2
    v['CP10'] = 'HOLDS' if (POP in hr and BYROW in hr and len(hr) == len(hr0) and len(moved) == exp_moved and
                            all(lab.get(t) == 'MEASURED BY ' + c for t, c in NEW_LABELS.items()) and
                            all(a.rstrip().endswith('UNMEASURED') for a, b in moved if a.startswith('PLAIN '))) else 'FALSE'
    one = lambda f: read(os.path.join(outdir, f))
    v['CP11'] = 'HOLDS' if (one('chain-logs-selftest.out') == ['SELFTEST PASS: 5 of 5 arms'] and
                            one('headline-rows-selftest.out') == ['SELFTEST PASS: 3 of 3 arms'] and
                            one('row920-mutants.out')[-1] == 'row920_mutants: 1 of 1 red exactly their named arms') else 'FALSE'
    for k in RECORDED:
        print('%-5s %s' % (k, v[k]))
    held = sum(1 for k in RECORDED if v[k] == 'HOLDS')
    print('score_922: %d of %d scored predictions HOLD; not HOLDS: %s (CP9 is read by the stored runs\' own diff -r)' % (
        held, len(RECORDED), ' '.join('%s %s' % (k, v[k]) for k in RECORDED if v[k] != 'HOLDS') or 'none'))
    same = all(v[k] == RECORDED[k] for k in RECORDED)
    print('score_922: the run %s the recorded verdicts' % ('REPRODUCES' if same else 'DOES NOT REPRODUCE'))
    return 0 if same else 1


if __name__ == '__main__':
    if len(sys.argv) != 2 or not os.path.isdir(sys.argv[1]):
        print('usage: score_922.py OUTDIR')
        sys.exit(2)
    sys.exit(main(sys.argv[1]))
