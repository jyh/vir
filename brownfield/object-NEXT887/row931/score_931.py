#!/usr/bin/env python3
"""score_931.py — STATUS-vir row 931: the verdicts of PREDICTIONS-CHAIN-LOGS-931 (CL1-CL12), derived from the bytes run_931.sh
writes into OUT, the stored red (red/run930-asis), regen-931.out and row930's stored outputs. The typed values below are the
PREDICTIONS' own (title, span, per-stage logs, populations), transcribed, never read from a run; CL8's three expected files are
derived from row930's stored bytes by the page's rewrites.

usage (from brownfield/): python3 -I -B object-NEXT887/row931/score_931.py OUT   (rc 0 iff the verdicts are RECORDED's)"""
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
NX = os.path.dirname(HERE)
NEW = ('the hardened fix-packet gaps (rows 755-760)', (652, 659), [{652, 653, 654}, {655, 656}, {657, 658, 659}])
UNCOV = ('uncovered_924: 38 chains; logs 1062 (bf-1..bf-1066); in a declared span 980; in none 82: 1..50, 86, 304, '
         '995..1020, 1063..1066')
POP = "== population: 9 distinct numbers in no span cited by a chain's own files: 5, 7, 26, 86, 304, 1063..1066"
RED = {'shim-930-unpinned.out': ([('K=37 --chains 37', 'K=38 --chains 38'), ('K=37 --late --chains 37', 'K=38 --late --chains 38'),
                                  ('1..37', '1..38'), ('R2 K=38', 'R2 K=39')], 4),
       'score-930.out': ([('CL13  HOLDS ', 'CL13  FALSE (RECORDED HOLDS)'),
                          ('score_930: 13 of 13 HOLD; reproduces RECORDED', 'score_930: 12 of 13 HOLD; DIFFERS from RECORDED')], 2),
       'plants-930.out': ([('flips CL13 as named', 'flips - NOT AS NAMED'),
                           ('plants_930: 12 of 12 flip as named', 'plants_930: 11 of 12 flip as named')], 2)}
STORED = ['census-930.out', 'census-selftest.out', 'chain-logs-930.out', 'chain-logs-selftest.out', 'headline-rows.out',
          'late-37.out', 'plants-930.out', 'score-930.out', 'shim-930-unpinned.out', 'shim-930.out', 'uncovered-930.out']
RECORDED = {'CL1': 'HOLDS', 'CL2': 'HOLDS', 'CL3': 'HOLDS', 'CL4': 'HOLDS', 'CL5': 'HOLDS', 'CL6': 'HOLDS', 'CL7': 'HOLDS',
            'CL8': 'HOLDS', 'CL9': 'HOLDS', 'CL10': 'HOLDS', 'CL11': 'HOLDS', 'CL12': 'HOLDS'}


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
    cl = rd(os.path.join(out, 'chain-logs-931.out'))
    secs = sections(cl)
    lines = cl.splitlines()
    a = next((i for i, l in enumerate(lines) if l.startswith('== ' + NEW[0] + ':')), None)
    b = next((i for i, l in enumerate(lines) if l.startswith('LIMITS:')), None)
    new_part = lines[a:b] if a is not None and b is not None else ['?']
    strip = '\n'.join(lines[:a] + lines[b:]) + '\n' if a is not None and b is not None else ''
    v['CL1'] = cl != '' and 'REFUSED' not in cl and len(secs) == 38 and not any(
        w in l for l in new_part for w in ('WIDE', 'REFUSED', 'OWNED BY')) and \
        strip == rd(os.path.join(NX, 'row930', 'chain-logs-930.out'))
    v['CL2'] = chain_ok(secs, *NEW)
    v['CL3'] = rd(os.path.join(out, 'chain-logs-selftest.out')) == 'SELFTEST PASS: 5 of 5 arms\n' and \
        rd(os.path.join(out, 'census-selftest.out')) == 'SELFTEST PASS: 2 of 2 arms\n'
    v['CL4'] = rd(os.path.join(out, 'uncovered-931.out')) == UNCOV + '\n'
    hr = rd(os.path.join(out, 'headline-rows.out'))
    v['CL5'] = hr != '' and hr == rd(os.path.join(NX, 'row930', 'headline-rows.out'))
    cen = rd(os.path.join(out, 'census-931.out')).splitlines()
    rows = [l for l in cen if re.match(r'^\s*38 ', l)]
    v['CL6'] = bool(cen) and cen[0].startswith('census_928: 38 chains, 344 chain files;') and '13 in no span' in cen[0] and \
        POP in cen and '   cited by two or more chains: 0' in cen and cen[-1:] == ['census_928: rc 0'] and \
        len(rows) == 1 and bool(re.search(r' ·\s+0\s*$', rows[0])) and any(
            l.startswith('CONTROLS: line-by-line reading = whole-file reading on every chain file: yes; every NO-SPAN log in '
                         'uncovered_924\'s population: yes') for l in cen)
    lb = late_block(rd(os.path.join(out, 'late-38.out')))
    v['CL7'] = lb is not None and lb == late_block(rd(os.path.join(NX, 'row930', 'late-37.out')))
    red = os.path.join(HERE, 'red', 'run930-asis')
    ok = os.path.isdir(red) and sorted(os.listdir(red)) == STORED and \
        rd(os.path.join(HERE, 'red', 'run930-asis.stdout')).rstrip('\n').endswith('run_930: rc 1')
    for f in STORED:
        old = rd(os.path.join(NX, 'row930', f))
        exp = old
        if f in RED:
            rw, n = RED[f]
            for x, y in rw:
                exp = exp.replace(x, y)
            moved = sum(p != q for p, q in zip(old.splitlines(), exp.splitlines()))
            ok = ok and moved == n
        ok = ok and old != '' and rd(os.path.join(red, f)) == exp
    v['CL8'] = ok
    rg = rd(os.path.join(HERE, 'regen-931.out')).splitlines()
    v['CL9'] = 'run_930 (against row930): rc=0 last=[run_930: rc 0] files=11 same=11 differ=0 extra=0' in rg
    old = [l for l in rd(os.path.join(NX, 'row930', 'regen-930.out')).splitlines() if not l.startswith('regen_')]
    twelve = [l for l in rg if not l.startswith(('regen_', 'run_930 '))]
    v['CL10'] = bool(old) and twelve == old and v['CL9'] and rg[-1:] == ['regen_931: rc 0']
    diffs = [l.split()[1] for l in rg if l.startswith('  DIFFERS ')]
    v['CL11'] = v['CL10'] and not [d for d in diffs if 'mutant' in d]
    shl = rd(os.path.join(out, 'shim-931.out')).splitlines()
    v['CL12'] = len(shl) == 7 and shl[-1] == 'shim_929: 6 of 6 hold' and \
        shl[0].startswith('E1 K=38 --chains 38 ') and shl[0].endswith('IDENTICAL') and \
        shl[1].startswith('E2 K=38 --late --chains 38 ') and shl[1].endswith('IDENTICAL') and \
        shl[5].startswith('R2 K=39 rc=5 [REFUSED: chain_logs_at.py takes K in 1..38 first')
    return {k: 'HOLDS' if ok else 'FALSE' for k, ok in v.items()}


def main():
    if len(sys.argv) != 2:
        print('usage: score_931.py OUT')
        return 2
    got = verdicts(sys.argv[1])
    for k in RECORDED:
        print('%-5s %-5s %s' % (k, got[k], '' if got[k] == RECORDED[k] else '(RECORDED %s)' % RECORDED[k]))
    print('score_931: %d of %d HOLD; %s' % (sum(x == 'HOLDS' for x in got.values()), len(got),
                                          'reproduces RECORDED' if got == RECORDED else 'DIFFERS from RECORDED'))
    return 0 if got == RECORDED else 1


if __name__ == '__main__':
    sys.exit(main())
