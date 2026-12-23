#!/usr/bin/env python3
"""score_924.py — STATUS-vir row 924: score PREDICTIONS-CHAIN-LOGS-924's CS1-CS7, CS9 and CS10 (with Add. 1's CS1' and CS10')
from a run_924 output directory and row 923's stored outputs. CS8 is the six stored runs regenerating, read by their own diff -r
(RESULTS-CHAIN-LOGS-924). Every EXPECTED stage figure below is one the pin states (f8e8c1d9); none is read from the run. The 19
newly measured theorems are derived from row 923's stored headline-rows.out (its UNMEASURED lines), never typed.

CS1 (as pinned) and CS2 are read from row924_mutants' report lines: each mutant restores the rule as it stood at the pin.
Stage lines are read by chain_logs' fixed columns (`  %-40s %3d  %s`), never a regex split.
RECORDED is the verdict set RESULTS-CHAIN-LOGS-924 states: rc 0 iff the run reproduces it.

usage (from brownfield/): python3 -I object-NEXT887/row924/score_924.py OUTDIR"""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
OBJ = os.path.dirname(HERE)
STORED923 = os.path.join(OBJ, 'row923')   # plants_924.py points this at a planted copy

T24 = 'the probes through the proved compiler (rows 517-527)'
T25 = 'sudo p1 through the B chain (row 705)'
T26 = 'c-ares item 5 at x86 (row 722)'
TAIL = {T24: '(35 numbers), 34 attributed, 1 UNCITED, 0 ABSENT', T25: '(12 numbers), 12 attributed, 0 UNCITED, 0 ABSENT',
        T26: '(45 numbers), 45 attributed, 0 UNCITED, 0 ABSENT'}
UNCITED24 = ['  UNCITED bf-54  Brownfield.TLLiftPhi']
STAGES = {
    T24: [('stage A, u32_add typed (row 517)', 2, '51..52'), ('stage B, u32_add_x86_proved (row 517)', 3, '53, 55, 61'),
          ('land (row 518)', 4, '56..59'), ('the target-side price (row 520)', 0, ''),
          ('u32_add concrete, steps 1-4 (row 521)', 16, '62..77'), ('autoImplicit off (row 522)', 1, '60'),
          ('land concrete (row 524)', 3, '78..80'), ('ilen survey (row 525)', 0, ''), ('land 1 && 1 (row 526)', 2, '81..82'),
          ('land every a b (row 527)', 3, '83..85')],
    T25: [('0a', 1, '400'), ('0b', 3, '401..403'), ('1', 1, '404'), ('2', 2, '405..406'), ('3', 1, '407'), ('4', 2, '408..409'),
          ('item 5 at x86', 2, '410..411')],
    T26: [('size 0a', 1, '412'), ('size 0b', 3, '413..415'), ('size 1', 1, '416'), ('size 2', 2, '417..418'),
          ('size 3', 1, '419'), ('size 4', 2, '420..421'),
          ('count 0a', 1, '422'), ('count 0b', 3, '423..425'), ('count 1', 1, '426'), ('count 2', 2, '427..428'),
          ('count 3', 1, '429'), ('count 4', 2, '430..431'),
          ('1.12.0 writer 0a', 1, '432'), ('1.12.0 writer 0b', 4, '433..436'), ('1.12.0 writer 1', 1, '437'),
          ('1.12.0 writer 2', 2, '438..439'), ('1.12.0 writer 3', 2, '440..441'), ('1.12.0 writer 4', 2, '442..443'),
          ('1.11.0 writer 0a', 1, '444'), ('1.11.0 writer 0b', 2, '445..446'), ('1.11.0 writer 1', 1, '447'),
          ('1.11.0 writer 2', 2, '448..449'), ('1.11.0 writer 3', 1, '450'), ('1.11.0 writer 4', 2, '451..452'),
          ('1.11.0 writer tight', 2, '453..454'), ('versions', 2, '455..456')]}
ROW_TOTAL = {T25: 12, T26: 45}   # row 705's "12 logs", row 722's "45 logs"
WIDE = '  WIDE    bf-196..456 in RESULTS-CARES-VERSIONS-X86.md (read as its two ends; a population or a typo, never a run)'
M1_LINE = '  --chains 24: 24 sections; last: == %s: span bf-51..bf-85 (35 numbers), 0 attributed, 0 UNCITED, 35 ABSENT' % T24
LABEL = lambda row: (T24 if 517 <= row <= 527 else T25 if row == 705 else T26 if row == 722 else None)
POP = ('POPULATION 74 theorems (HEADLINES-BROWNFIELD-X86.tsv + HEADLINES-BROWNFIELD-X86-HARDENED.tsv); MEASURED 74; '
       'UNMEASURED 0')
BYROW = 'UNMEASURED by adding row: '
RECORDED = {'CS1': 'FALSE', "CS1'": 'HOLDS', 'CS2': 'HOLDS', 'CS3': 'FALSE', 'CS4': 'FALSE', 'CS5': 'HOLDS', 'CS6': 'HOLDS',
            'CS7': 'HOLDS', 'CS9': 'HOLDS', 'CS10': 'HOLDS'}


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
    lines = [l for l in body if not l.lstrip().startswith(('UNCITED', 'ABSENT', 'WIDE'))]
    got = [(l[2:42].rstrip(), int(l[43:46]), l[48:]) for l in lines
           if len(l) >= 48 and l[42] == ' ' and l[43:46].strip().isdigit() and l[46:48] == '  ']
    return got if len(got) == len(lines) else None


def main(outdir):
    read = lambda p: open(p, encoding='utf-8').read().splitlines()
    full = read(os.path.join(outdir, 'chain-logs-924.out'))
    mut = read(os.path.join(outdir, 'row924-mutants.out'))
    secs = sections(full)
    sec = lambda t: [x for x in secs if x[0].startswith('== ' + t + ':')]
    v = {}
    # CS1 as pinned: the rule at the pin (M2 restores it) gives 26 sections and no REFUSED
    m2 = [l for l in mut if l.startswith('  --chains 26: ')]
    v['CS1'] = 'HOLDS' if m2 == ['  --chains 26: 26 sections; last: ' + (sec(T26)[0][0] if len(sec(T26)) == 1 else '?')] \
        else 'FALSE'
    wides = [l for l in full if l.lstrip().startswith('WIDE')]
    v["CS1'"] = ('HOLDS' if not any(l.startswith('REFUSED') for l in full) and len(secs) == 26 and wides == [WIDE] and
                 len(sec(T26)) == 1 and WIDE in sec(T26)[0][1] else 'FALSE')
    v['CS2'] = 'HOLDS' if M1_LINE in mut else 'FALSE'
    for k, t in (('CS3', T24), ('CS4', T25), ('CS5', T26)):
        s = sec(t)
        got = stage_lines(s[0][1]) if len(s) == 1 else None
        unc = [l for l in s[0][1] if l.startswith('  UNCITED')] if len(s) == 1 else None
        v[k] = ('HOLDS' if got == STAGES[t] and s[0][0].endswith(TAIL[t]) and
                unc == (UNCITED24 if t == T24 else []) else 'FALSE')
    tot = lambda t: (int(sec(t)[0][0].split('), ')[1].split(' attributed')[0]) if len(sec(t)) == 1 else None)
    v['CS6'] = 'HOLDS' if all(tot(t) == n for t, n in ROW_TOTAL.items()) else 'FALSE'
    # CS7: the first twenty-three sections and LIMITS byte-identical to row 923's stored output
    cut = [i for i, l in enumerate(full) if l.startswith('== ' + T24)]
    lim = [i for i, l in enumerate(full) if l.startswith('LIMITS')]
    old = full[:cut[0]] + full[lim[0]:] if cut and lim else None
    v['CS7'] = 'HOLDS' if old == read(os.path.join(STORED923, 'chain-logs-923.out')) else 'FALSE'
    # CS9: the population; the 19 (row 923's UNMEASURED lines) each carry their chain's label; every other line unchanged
    hr = read(os.path.join(outdir, 'headline-rows.out'))
    hr0 = read(os.path.join(STORED923, 'headline-rows.out'))
    new = {l.split()[1]: int(l.split()[3]) for l in hr0 if l.startswith('PLAIN ') and l.rstrip().endswith('UNMEASURED')}
    lab = {l.split()[1]: l.split('  ')[-1].strip() for l in hr if l.startswith(('PLAIN ', 'HARDENED '))}
    moved = [(a, b) for a, b in zip(hr0, hr) if a != b]
    v['CS9'] = 'HOLDS' if (POP in hr and BYROW in hr and len(hr) == len(hr0) and len(new) == 19 and
                           len(moved) == len(new) + 2 and
                           all(LABEL(r) and lab.get(t) == 'MEASURED BY ' + LABEL(r).split(' (')[0] for t, r in new.items()) and
                           all(a.rstrip().endswith('UNMEASURED') for a, b in moved if a.startswith('PLAIN '))) else 'FALSE'
    one = lambda f: read(os.path.join(outdir, f))
    v['CS10'] = 'HOLDS' if (one('chain-logs-selftest.out') == ['SELFTEST PASS: 5 of 5 arms'] and
                            one('headline-rows-selftest.out') == ['SELFTEST PASS: 3 of 3 arms'] and
                            one('row920-mutants.out')[-1] == 'row920_mutants: 1 of 1 red exactly their named arms' and
                            mut[-1] == 'row924_mutants: 2 of 2 red exactly their named arms') else 'FALSE'
    for k in RECORDED:
        print('%-5s %s' % (k, v[k]))
    held = sum(1 for k in RECORDED if v[k] == 'HOLDS')
    print('score_924: %d of %d scored predictions HOLD; not HOLDS: %s (CS8 is read by the stored runs\' own diff -r)' % (
        held, len(RECORDED), ' '.join('%s %s' % (k, v[k]) for k in RECORDED if v[k] != 'HOLDS') or 'none'))
    same = all(v[k] == RECORDED[k] for k in RECORDED)
    print('score_924: the run %s the recorded verdicts' % ('REPRODUCES' if same else 'DOES NOT REPRODUCE'))
    return 0 if same else 1


if __name__ == '__main__':
    if len(sys.argv) != 2 or not os.path.isdir(sys.argv[1]):
        print('usage: score_924.py OUTDIR')
        sys.exit(2)
    sys.exit(main(sys.argv[1]))
