#!/usr/bin/env python3
"""score_929.py — STATUS-vir row 929: the verdicts of PREDICTIONS-CHAIN-LOGS-929 (CL1-CL14 and CL11'), derived from the bytes
run_929.sh writes into OUT, the stored red (red/run928-unpinned), regen-929.out, regen-928.out and row926's stored reports.
The typed values below are the PREDICTIONS' own (titles, spans, per-stage counts, populations), transcribed, never read from
a run.

usage (from brownfield/): python3 -I -B object-NEXT887/row929/score_929.py OUT   (rc 0 iff the verdicts are RECORDED's)"""
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
NX = os.path.dirname(HERE)
NEW = [('stage-3 step profiles (rows 611-613)', (346, 347), [1, 0, 1]),
       ('#stmt_rename (row 591)', (348, 349), [2]),
       ('sudo item 5 at L2, D6 (row 704)', (350, 352), [3]),
       ('c-ares at L2 (row 709)', (353, 399), [9, 4, 4, 7, 6, 6, 3, 3, 3, 2])]
UNCOV = ('uncovered_924: 35 chains; logs 1062 (bf-1..bf-1066); in a declared span 956; in none 106: 1..50, 86, 304, 457..472, '
         '652..659, 995..1020, 1063..1066')
POP = "== population: 9 distinct numbers in no span cited by a chain's own files: 5, 7, 26, 86, 304, 1063..1066"
LATE = ['  TAKEN musl v1.1.2: 1063..1066 (M C B R G)', '  TAKEN adler plain S2B: 304 (3)',
        '  TAKEN the probes through the proved compiler: 86 (land every a b (row 527))',
        '  LIMIT the block stepper: 5, 7, 26', '  UNDECLARED (past a span end, cited, in no span, not in LATE): none',
        '  6 logs taken in 3 chains; 3 numbers a LIMIT in 1 chains']
RED = {'CS5', 'CS6', 'LT1', 'LT2', 'LT3', 'LT4', 'LT9'}
RECORDED = {'CL1': 'FALSE', 'CL2': 'HOLDS', 'CL3': 'HOLDS', 'CL4': 'HOLDS', 'CL5': 'HOLDS', 'CL6': 'HOLDS', 'CL7': 'HOLDS',
            'CL8': 'HOLDS', 'CL9': 'HOLDS', 'CL10': 'HOLDS', 'CL11': 'HOLDS', "CL11'": 'HOLDS', 'CL12': 'HOLDS',
            'CL13': 'HOLDS', 'CL14': 'HOLDS'}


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


def chain_ok(secs, title, span, per):
    if title not in secs:
        return False
    head, body = secs[title]
    n = sum(per)
    want = '== %s: span bf-%d..bf-%d (%d numbers), %d attributed, 0 UNCITED, 0 ABSENT' % (
        title, span[0], span[1], span[1] - span[0] + 1, n)
    got = [int(m.group(1)) for m in (re.match(r'^  .{40} +(\d+)', l) for l in body) if m]
    return head == want and got == per and len(body) == len(per)


def verdicts(out):
    v = {}
    cl = rd(os.path.join(out, 'chain-logs-929.out'))
    secs = sections(cl)
    lines = cl.splitlines()
    a = next((i for i, l in enumerate(lines) if l.startswith('== ' + NEW[0][0] + ':')), None)
    b = next((i for i, l in enumerate(lines) if l.startswith('LIMITS:')), None)
    new_part = lines[a:b] if a is not None and b is not None else ['?']
    strip = '\n'.join(lines[:a] + lines[b:]) + '\n' if a is not None and b is not None else ''
    v['CL1'] = cl != '' and 'REFUSED' not in cl and len(secs) == 35 and not any('WIDE' in l for l in new_part) and \
        'OWNED BY' not in cl and strip == rd(os.path.join(NX, 'row926', 'chain-logs-926.out'))   # as pinned: "anywhere"
    for cid, (title, span, per) in zip(('CL2', 'CL3', 'CL4', 'CL5'), NEW):
        v[cid] = chain_ok(secs, title, span, per)
    v['CL6'] = rd(os.path.join(out, 'chain-logs-selftest.out')) == 'SELFTEST PASS: 5 of 5 arms\n' and \
        rd(os.path.join(out, 'census-selftest.out')) == 'SELFTEST PASS: 2 of 2 arms\n'
    v['CL7'] = rd(os.path.join(out, 'uncovered-929.out')) == UNCOV + '\n'
    hr = rd(os.path.join(out, 'headline-rows.out'))
    v['CL8'] = hr != '' and hr == rd(os.path.join(NX, 'row926', 'headline-rows.out'))
    cen = rd(os.path.join(out, 'census-929.out')).splitlines()
    v['CL9'] = POP in cen and '   cited by two or more chains: 0' in cen and cen[-1:] == ['census_928: rc 0'] and any(
        l.startswith('CONTROLS: line-by-line reading = whole-file reading on every chain file: yes; every NO-SPAN log in '
                     'uncovered_924\'s population: yes') for l in cen)
    lt = rd(os.path.join(out, 'late-35.out')).splitlines()
    k = next((i for i, l in enumerate(lt) if l.startswith('LATE (row 928):')), None)
    v['CL10'] = k is not None and sorted(lt[k + 3:]) == sorted(LATE) and len(lt) == k + 3 + len(LATE)
    red = rd(os.path.join(HERE, 'red', 'run928-unpinned', 'score-928.out')).splitlines()
    moved = set(l.split()[0] for l in red if '(RECORDED ' in l)
    v['CL11'] = moved == RED and red[-1:] == ['score_928: 9 of 20 HOLD; DIFFERS from RECORDED'] and \
        rd(os.path.join(HERE, 'red', 'run928-unpinned.stdout')).rstrip('\n').endswith('run_928: rc 1')
    rg = rd(os.path.join(HERE, 'regen-929.out')).splitlines()
    v["CL11'"] = 'run_928 (against row928): rc=0 last=[run_928: rc 0] files=10 same=10 differ=0 extra=0' in rg
    old = [l for l in rd(os.path.join(NX, 'row928', 'regen-928.out')).splitlines() if not l.startswith('regen_')]
    ten = [l for l in rg if not l.startswith(('regen_', 'run_928 '))]
    v['CL12'] = bool(old) and ten == old and v["CL11'"] and rg[-1:] == ['regen_929: rc 0']
    diffs = [l.split()[1] for l in rg if l.startswith('  DIFFERS ')]
    v['CL13'] = v['CL12'] and not [d for d in diffs if 'mutant' in d]
    sh = rd(os.path.join(out, 'shim-929.out')).splitlines()
    v['CL14'] = sh[-1:] == ['shim_929: 6 of 6 hold']
    return {k: 'HOLDS' if ok else 'FALSE' for k, ok in v.items()}


def main():
    if len(sys.argv) != 2:
        print('usage: score_929.py OUT')
        return 2
    got = verdicts(sys.argv[1])
    for k in RECORDED:
        print('%-5s %-5s %s' % (k, got[k], '' if got[k] == RECORDED[k] else '(RECORDED %s)' % RECORDED[k]))
    print('score_929: %d of %d HOLD; %s' % (sum(x == 'HOLDS' for x in got.values()), len(got),
                                          'reproduces RECORDED' if got == RECORDED else 'DIFFERS from RECORDED'))
    return 0 if got == RECORDED else 1


if __name__ == '__main__':
    sys.exit(main())
