#!/usr/bin/env python3
"""score_935.py — STATUS-vir row 935: the verdicts of PREDICTIONS-CHAIN-LOGS-935 (CL1-CL13), derived from the bytes run_935.sh
writes into OUT, the stored control (control/), regen-935.out and row932's stored outputs. The typed values below are the
PREDICTIONS' own (titles, spans, per-stage logs, populations, the census's figures), transcribed, never read from a run; CL8's
and CL12's expected bytes are derived from row932's stored files by the page's rewrites. The helpers rd, sections, logset,
chain_ok and late_block are score_932's, copied verbatim.

usage (from brownfield/): python3 -I -B object-NEXT887/row935/score_935.py OUT   (rc 0 iff the verdicts are RECORDED's)"""
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
NX = os.path.dirname(HERE)
NEW = [('the first-step spike (rows 468-479)', (1, 25), [set(range(1, 26))]),
       ("T's layer and BF5 over it (rows 510-515)", (26, 50),
        [set(range(26, 30)), set(range(30, 47)), {47, 48}, {49, 50}])]
UNCOV = 'uncovered_924: 42 chains; logs 1062 (bf-1..bf-1066); in a declared span 1056; in none 6: 86, 304, 1063..1066'
POP = "== population: 6 distinct numbers in no span cited by a chain's own files: 86, 304, 1063..1066"
SHIM_RW = ([('K=40 --chains 40', 'K=42 --chains 42'), ('K=40 --late --chains 40', 'K=42 --late --chains 42'),
            ('1..40', '1..42'), ('R2 K=41', 'R2 K=43')], 4)
LATE_GONE = '  LIMIT the block stepper: 5, 7, 26'
LATE_RW = ('  6 logs taken in 3 chains; 3 numbers a LIMIT in 1 chains', '  6 logs taken in 3 chains; 0 numbers a LIMIT in 0 chains')
# RECORDED is the first run's reading (RESULTS-CHAIN-LOGS-935): CL7 and CL12 FALSE as worded, both by PREDICTIONS-T-LAYER:66's
# placeholder `logs/bf-0NN.log`, which the tool reads as a citation of bf-0 (and CL7's 10 by a needle defect of the page's own).
RECORDED = {'CL1': 'HOLDS', 'CL2': 'HOLDS', 'CL3': 'HOLDS', 'CL4': 'HOLDS', 'CL5': 'HOLDS', 'CL6': 'HOLDS', 'CL7': 'FALSE',
            'CL8': 'HOLDS', 'CL9': 'HOLDS', 'CL10': 'HOLDS', 'CL11': 'HOLDS', 'CL12': 'FALSE', 'CL13': 'HOLDS'}


def rd(p):
    return open(p, encoding='utf-8').read() if os.path.exists(p) else ''


def sections(text):
    """title -> (header line, [stage lines]) for every `== ` section"""
    out, cur = {}, None
    for line in text.splitlines():
        if line.startswith('== '):
            cur = line[3:line.index(': span ')] if ': span ' in line else line
            out[cur] = (line, [])
        elif line.startswith('LIMITS:'):
            cur = None
        elif cur:
            out[cur][1].append(line)
    return out


def logset(s):
    """`457..459, 463` -> {457, 458, 459, 463}"""
    out = set()
    for part in s.split(','):
        part = part.strip()
        m = re.match(r'^(\d+)\.\.(\d+)$', part)
        if m:
            out.update(range(int(m.group(1)), int(m.group(2)) + 1))
        elif part.isdigit():
            out.add(int(part))
        else:
            return None
    return out


def chain_ok(secs, title, span, per):
    if title not in secs:
        return False
    head, body = secs[title]
    n = sum(len(s) for s in per)
    want = '== %s: span bf-%d..bf-%d (%d numbers), %d attributed, 0 UNCITED, 0 ABSENT' % (
        title, span[0], span[1], span[1] - span[0] + 1, n)
    got = []
    for line in body:   # chain_logs' fixed columns: '  %-40s %3d  %s'
        if len(line) < 46 or not line[43:46].strip().isdigit():
            return False
        got.append((int(line[43:46]), logset(line[48:])))
    return head == want and got == [(len(s), s) for s in per]


def late_block(text):
    ls = text.splitlines()
    k = next((i for i, l in enumerate(ls) if l.startswith('LATE (row 928):')), None)
    return None if k is None else ls[k:]


def verdicts(out):
    v = {}
    cl = rd(os.path.join(out, 'chain-logs-935.out'))
    secs = sections(cl)
    lines = cl.splitlines()
    a = next((i for i, l in enumerate(lines) if l.startswith('== ' + NEW[0][0] + ':')), None)
    b = next((i for i, l in enumerate(lines) if l.startswith('LIMITS:')), None)
    new_part = lines[a:b] if a is not None and b is not None else ['?']
    strip = '\n'.join(lines[:a] + lines[b:]) + '\n' if a is not None and b is not None else ''
    v['CL1'] = cl != '' and 'REFUSED' not in cl and len(secs) == 42 and len(new_part) > 1 and \
        new_part[0].startswith('== ' + NEW[0][0] + ':') and any(l.startswith('== ' + NEW[1][0] + ':') for l in new_part) and \
        not any(w in l for l in new_part for w in ('WIDE', 'REFUSED', 'OWNED BY')) and \
        strip == rd(os.path.join(NX, 'row932', 'chain-logs-932.out'))
    v['CL2'] = chain_ok(secs, *NEW[0])
    v['CL3'] = chain_ok(secs, *NEW[1])
    v['CL4'] = rd(os.path.join(out, 'chain-logs-selftest.out')) == 'SELFTEST PASS: 5 of 5 arms\n' and \
        rd(os.path.join(out, 'census-selftest.out')) == 'SELFTEST PASS: 2 of 2 arms\n'
    v['CL5'] = rd(os.path.join(out, 'uncovered-935.out')) == UNCOV + '\n'
    hr = rd(os.path.join(out, 'headline-rows.out'))
    v['CL6'] = hr != '' and hr == rd(os.path.join(NX, 'row932', 'headline-rows.out'))
    cen = rd(os.path.join(out, 'census-935.out')).splitlines()
    rows = [l for l in cen if re.match(r'^\s*(41|42) ', l)]
    c27 = [l for l in cen if re.match(r'^\s*27 the block stepper ', l)]
    v['CL7'] = bool(cen) and cen[0].startswith('census_928: 42 chains, 360 chain files;') and \
        cen[0].endswith(', 10 in no span)') and POP in cen and '   cited by two or more chains: 0' in cen and \
        cen[-1:] == ['census_928: rc 0'] and len(rows) == 2 and all(re.search(r' ·\s+0\s*$', r) for r in rows) and \
        len(c27) == 1 and re.search(r'\s4 ·\s+0\s*$', c27[0]) is not None and any(
            l.startswith('CONTROLS: line-by-line reading = whole-file reading on every chain file: yes; every NO-SPAN log in '
                         'uncovered_924\'s population: yes') for l in cen)
    old = rd(os.path.join(NX, 'row932', 'shim-932.out'))
    exp = old
    for x, y in SHIM_RW[0]:
        exp = exp.replace(x, y)
    moved = sum(p != q for p, q in zip(old.splitlines(), exp.splitlines()))
    noP = rd(os.path.join(HERE, 'control', 'shim-noP.out'))
    v['CL8'] = old != '' and moved == SHIM_RW[1] and noP == exp and \
        rd(os.path.join(HERE, 'control', 'shim-P42.out')) == noP and noP.endswith('shim_929: 6 of 6 hold\n')
    rg = rd(os.path.join(HERE, 'regen-935.out')).splitlines()
    v['CL9'] = 'run_932 (against row932): rc=0 last=[run_932: rc 0] files=10 same=10 differ=0 extra=0' in rg
    prev = [l for l in rd(os.path.join(NX, 'row932', 'regen-932.out')).splitlines() if not l.startswith('regen_')]
    fourteen = [l for l in rg if not l.startswith(('regen_', 'run_932 '))]
    v['CL10'] = bool(prev) and fourteen == prev and v['CL9'] and rg[-1:] == ['regen_935: rc 0']
    diffs = [l.split()[1] for l in rg if l.startswith('  DIFFERS ')]
    v['CL11'] = v['CL10'] and not [d for d in diffs if 'mutant' in d]
    lb = late_block(rd(os.path.join(out, 'late-42.out')))
    ob = late_block(rd(os.path.join(NX, 'row932', 'late-40.out')))
    want = None
    if ob is not None and ob.count(LATE_GONE) == 1 and ob.count(LATE_RW[0]) == 1:
        want = [LATE_RW[1] if l == LATE_RW[0] else l for l in ob if l != LATE_GONE]
    v['CL12'] = lb is not None and want is not None and lb == want
    shl = rd(os.path.join(out, 'shim-935.out')).splitlines()
    v['CL13'] = len(shl) == 7 and shl[-1] == 'shim_929: 6 of 6 hold' and \
        shl[0].startswith('E1 K=42 --chains 42 ') and shl[0].endswith('IDENTICAL') and \
        shl[1].startswith('E2 K=42 --late --chains 42 ') and shl[1].endswith('IDENTICAL') and \
        shl[5].startswith('R2 K=43 rc=5 [REFUSED: chain_logs_at.py takes K in 1..42 first')
    return {k: 'HOLDS' if ok else 'FALSE' for k, ok in v.items()}


def main():
    if len(sys.argv) != 2:
        print('usage: score_935.py OUT')
        return 2
    got = verdicts(sys.argv[1])
    for k in RECORDED:
        print('%-5s %-5s %s' % (k, got[k], '' if got[k] == RECORDED[k] else '(RECORDED %s)' % RECORDED[k]))
    print('score_935: %d of %d HOLD; %s' % (sum(x == 'HOLDS' for x in got.values()), len(got),
                                          'reproduces RECORDED' if got == RECORDED else 'DIFFERS from RECORDED'))
    return 0 if got == RECORDED else 1


if __name__ == '__main__':
    sys.exit(main())
