#!/usr/bin/env python3
"""score_930.py — STATUS-vir row 930: the verdicts of PREDICTIONS-CHAIN-LOGS-930 (CL1-CL13), derived from the bytes run_930.sh
writes into OUT, the stored red (red/run929-asis), regen-930.out and row929's stored outputs. The typed values below are the
PREDICTIONS' own (titles, spans, per-stage logs, populations), transcribed, never read from a run; CL9's expected shim file is
derived from row929's stored bytes by the page's four rewrites.

usage (from brownfield/): python3 -I -B object-NEXT887/row930/score_930.py OUT   (rc 0 iff the verdicts are RECORDED's)"""
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
NX = os.path.dirname(HERE)
NEW = [('c-ares item 5 at x86 grounded (rows 724-729)', (457, 469),
        [{457, 458, 459}, {460, 461, 463}, {462, 464, 465}, {466, 467, 468, 469}]),
       ('T --poison-join (row 730)', (470, 472), [{470, 471, 472}])]
UNCOV = ('uncovered_924: 37 chains; logs 1062 (bf-1..bf-1066); in a declared span 972; in none 90: 1..50, 86, 304, '
         '652..659, 995..1020, 1063..1066')
POP = "== population: 9 distinct numbers in no span cited by a chain's own files: 5, 7, 26, 86, 304, 1063..1066"
REWRITES = [('K=35 --chains 35', 'K=37 --chains 37'), ('K=35 --late --chains 35', 'K=37 --late --chains 37'),
            ('1..35', '1..37'), ('R2 K=36', 'R2 K=38')]
STORED = ['census-929.out', 'census-selftest.out', 'chain-logs-929.out', 'chain-logs-selftest.out', 'headline-rows.out',
          'late-35.out', 'plants-929.out', 'score-929.out', 'shim-929.out', 'uncovered-929.out']
RECORDED = {'CL1': 'HOLDS', 'CL2': 'HOLDS', 'CL3': 'HOLDS', 'CL4': 'HOLDS', 'CL5': 'HOLDS', 'CL6': 'HOLDS', 'CL7': 'HOLDS',
            'CL8': 'HOLDS', 'CL9': 'HOLDS', 'CL10': 'HOLDS', 'CL11': 'HOLDS', 'CL12': 'HOLDS', 'CL13': 'HOLDS'}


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


def verdicts(out):
    v = {}
    cl = rd(os.path.join(out, 'chain-logs-930.out'))
    secs = sections(cl)
    lines = cl.splitlines()
    a = next((i for i, l in enumerate(lines) if l.startswith('== ' + NEW[0][0] + ':')), None)
    b = next((i for i, l in enumerate(lines) if l.startswith('LIMITS:')), None)
    new_part = lines[a:b] if a is not None and b is not None else ['?']
    strip = '\n'.join(lines[:a] + lines[b:]) + '\n' if a is not None and b is not None else ''
    v['CL1'] = cl != '' and 'REFUSED' not in cl and len(secs) == 37 and not any(
        w in l for l in new_part for w in ('WIDE', 'REFUSED', 'OWNED BY')) and \
        strip == rd(os.path.join(NX, 'row929', 'chain-logs-929.out'))
    for cid, (title, span, per) in zip(('CL2', 'CL3'), NEW):
        v[cid] = chain_ok(secs, title, span, per)
    v['CL4'] = rd(os.path.join(out, 'chain-logs-selftest.out')) == 'SELFTEST PASS: 5 of 5 arms\n' and \
        rd(os.path.join(out, 'census-selftest.out')) == 'SELFTEST PASS: 2 of 2 arms\n'
    v['CL5'] = rd(os.path.join(out, 'uncovered-930.out')) == UNCOV + '\n'
    hr = rd(os.path.join(out, 'headline-rows.out'))
    v['CL6'] = hr != '' and hr == rd(os.path.join(NX, 'row929', 'headline-rows.out'))
    cen = rd(os.path.join(out, 'census-930.out')).splitlines()
    rows = [l for l in cen if re.match(r'^\s*3[67] ', l)]
    v['CL7'] = bool(cen) and cen[0].startswith('census_928: 37 chains, 341 chain files;') and '13 in no span' in cen[0] and \
        POP in cen and '   cited by two or more chains: 0' in cen and cen[-1:] == ['census_928: rc 0'] and \
        len(rows) == 2 and all(re.search(r' ·\s+0\s*$', l) for l in rows) and any(
            l.startswith('CONTROLS: line-by-line reading = whole-file reading on every chain file: yes; every NO-SPAN log in '
                         'uncovered_924\'s population: yes') for l in cen)

    def late_block(text):
        ls = text.splitlines()
        k = next((i for i, l in enumerate(ls) if l.startswith('LATE (row 928):')), None)
        return None if k is None else ls[k:]
    lb = late_block(rd(os.path.join(out, 'late-37.out')))
    v['CL8'] = lb is not None and lb == late_block(rd(os.path.join(NX, 'row929', 'late-35.out')))
    red = os.path.join(HERE, 'red', 'run929-asis')
    ok = rd(os.path.join(HERE, 'red', 'run929-asis.stdout')).rstrip('\n').endswith('run_929: rc 0') and \
        sorted(os.listdir(red)) == STORED if os.path.isdir(red) else False
    for f in STORED:
        old = rd(os.path.join(NX, 'row929', f))
        if f == 'shim-929.out':
            exp = old
            for x, y in REWRITES:
                exp = exp.replace(x, y)
            moved = sum(p != q for p, q in zip(old.splitlines(), exp.splitlines()))
            ok = ok and moved == 4 and rd(os.path.join(red, f)) == exp
        else:
            ok = ok and old != '' and rd(os.path.join(red, f)) == old
    ok = ok and rd(os.path.join(red, 'score-929.out')).splitlines()[-1:] == ['score_929: 14 of 15 HOLD; reproduces RECORDED']
    v['CL9'] = ok
    rg = rd(os.path.join(HERE, 'regen-930.out')).splitlines()
    v['CL10'] = 'run_929 (against row929): rc=0 last=[run_929: rc 0] files=10 same=10 differ=0 extra=0' in rg
    old = [l for l in rd(os.path.join(NX, 'row929', 'regen-929.out')).splitlines() if not l.startswith('regen_')]
    eleven = [l for l in rg if not l.startswith(('regen_', 'run_929 '))]
    v['CL11'] = bool(old) and eleven == old and v['CL10'] and rg[-1:] == ['regen_930: rc 0']
    diffs = [l.split()[1] for l in rg if l.startswith('  DIFFERS ')]
    v['CL12'] = v['CL11'] and not [d for d in diffs if 'mutant' in d]
    sh = rd(os.path.join(out, 'shim-930.out'))
    shl = sh.splitlines()
    v['CL13'] = len(shl) == 7 and sh == rd(os.path.join(out, 'shim-930-unpinned.out')) and \
        shl[-1:] == ['shim_929: 6 of 6 hold'] and \
        shl[0].startswith('E1 K=37 --chains 37 ') and shl[0].endswith('IDENTICAL') and \
        shl[1].startswith('E2 K=37 --late --chains 37 ') and shl[1].endswith('IDENTICAL') and \
        shl[5].startswith('R2 K=38 rc=5 [REFUSED: chain_logs_at.py takes K in 1..37 first')
    return {k: 'HOLDS' if ok else 'FALSE' for k, ok in v.items()}


def main():
    if len(sys.argv) != 2:
        print('usage: score_930.py OUT')
        return 2
    got = verdicts(sys.argv[1])
    for k in RECORDED:
        print('%-5s %-5s %s' % (k, got[k], '' if got[k] == RECORDED[k] else '(RECORDED %s)' % RECORDED[k]))
    print('score_930: %d of %d HOLD; %s' % (sum(x == 'HOLDS' for x in got.values()), len(got),
                                          'reproduces RECORDED' if got == RECORDED else 'DIFFERS from RECORDED'))
    return 0 if got == RECORDED else 1


if __name__ == '__main__':
    sys.exit(main())
