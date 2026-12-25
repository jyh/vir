#!/usr/bin/env python3
"""score_925.py — STATUS-vir row 925: score PREDICTIONS-CHAIN-FORMS-925 FC1-FC9 from a run's census-925.out alone (verdicts
derived from the output's bytes, never typed), and exit 0 iff they reproduce RECORDED (CENSUS-CHAIN-FORMS-925's table).

usage (from brownfield/): python3 -I object-NEXT887/row925/score_925.py DIR     (DIR holds census-925.out)
"""
import os
import re
import sys

RECORDED = {'FC1': 'HOLDS', 'FC2': 'HOLDS', 'FC3': 'HOLDS', 'FC4': 'HOLDS', 'FC5': 'HOLDS', 'FC6': 'HOLDS', 'FC7': 'FALSE',
            'FC8': 'HOLDS', 'FC9': 'FALSE'}


def section(lines, head):
    """the lines of reading `head` (from `-- head ` to the next `-- ` or `## `)"""
    out, on = [], False
    for x in lines:
        if x.startswith('-- '):
            on = x.split()[1] == head
            continue
        if x.startswith('## '):
            on = False
        if on:
            out.append(x)
    return out


def block(sec, title):
    """the lines of one chain's block in a reading's section (its title line to the next chain or summary line)"""
    out, on = [], False
    for x in sec:
        if x.startswith('  ') and not x.startswith('   '):
            on = x.strip().startswith(title) and not x.strip().startswith('T2-ONLY')
            if on:
                continue
        if on:
            out.append(x)
    return out


def main(d):
    L = open(os.path.join(d, 'census-925.out'), encoding='utf-8').read().split('\n')
    v = {}
    src = [x for x in L if x.startswith('  COMMA RESULTS-S2B-SRC-A.md:15 ')]
    v['FC1'] = len(src) == 1 and src[0].endswith('items 215 216 218 220..222 224..227 229..231 241')
    sl = [x for x in L if x.startswith('  SLASH ') and ' items ' in x]
    v['FC2'] = bool(sl) and not any(re.search(r'\b(219|223)\b', x.split(' items ')[1]) for x in sl)
    r1 = block(section(L, 'R1'), 'crc32 S2B')
    mv = [x for x in r1 if x.strip().startswith('bf-')]
    v['FC3'] = ('    totals 53/4/0 -> 54/3/0 (attributed/UNCITED/ABSENT)' in r1 and
                mv == ["    bf-216: UNCITED -> srcInRange over eCv' (row 574)"])
    v['FC4'] = not block(section(L, 'R2'), 'crc32 S2B')
    p1 = '    stages 1·5·0·1·1·4·0 -> 1·3·1·2·1·2·2'
    pr = '    stages 4·3·5·0·14·0·3·0·2·3 -> 2·3·4·0·16·1·3·0·2·3'
    v['FC5'] = p1 in block(section(L, 'R3'), 'sudo p1')
    v['FC6'] = pr in block(section(L, 'R4'), 'the probes')
    s34 = section(L, 'R34')
    v['FC7'] = (pr in block(s34, 'the probes') and p1 in block(s34, 'sudo p1') and
                not any(x.startswith(('  T2-ONLY the probes', '  T2-ONLY sudo p1')) for x in s34))
    tot = [x for r in ('R3', 'R4', 'R34') for x in section(L, r) if x.startswith('    totals ')]
    v['FC8'] = bool(tot) and all(x.split()[1] == x.split()[3] for x in tot) and \
        not any('REFUSED' in x for r in ('R3', 'R4', 'R34') for x in section(L, r))
    runs = {re.search(r'run_9\d\d', x).group(0): x for x in L if re.search(r' run_9\d\d ', x)}

    def st(run, r):
        return re.search(r'\b%s (SAME|MOVES)' % r, runs[run]).group(1)
    early = ['run_916', 'run_918', 'run_920', 'run_921', 'run_922']
    v['FC9'] = (all(st(x, r) == 'SAME' for x in early for r in ('R0', 'R1', 'R2', 'R3', 'R4', 'R34', 'RALL')) and
                st('run_923', 'R1') == st('run_924', 'R1') == 'MOVES' and
                st('run_924', 'R3') == st('run_924', 'R4') == 'MOVES')
    got = {k: 'HOLDS' if v[k] else 'FALSE' for k in sorted(v)}
    for k in sorted(got):
        print('%s %s%s' % (k, got[k], '' if got[k] == RECORDED[k] else '   (RECORDED %s)' % RECORDED[k]))
    n = sum(1 for k in got if got[k] == 'HOLDS')
    same = got == RECORDED
    print('score_925: %d of %d HOLD; %s RECORDED' % (n, len(got), 'reproduces' if same else 'DOES NOT reproduce'))
    return 0 if same else 1


if __name__ == '__main__':
    sys.exit(main(sys.argv[1]))
