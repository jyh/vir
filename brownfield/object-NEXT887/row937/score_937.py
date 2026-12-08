#!/usr/bin/env python3
"""score_937.py — STATUS-vir row 937: the verdicts of PREDICTIONS-CHAIN-LOGS-937 (PH1-PH13), derived from the bytes run_937.sh
writes into OUT, this directory's stored files (red/, shapes-after.out, regen-937.out, guard-937.out) and row 935's stored outputs.
Typed values are the PREDICTIONS' own wording, transcribed (PH5's and PH6's rewrites, PH8's lines). Two values are derived from
git, never typed: the docstring lines the rule added (the pin e2d59cfd's docstring against the tool's), and the commit that stored
regen-937.out (PH11's scored sha).

usage (from brownfield/): python3 -I -B object-NEXT887/row937/score_937.py OUT   (rc 0 iff the verdicts are RECORDED's)"""
import ast
import difflib
import os
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
NX = os.path.dirname(HERE)
ROOT = os.path.dirname(NX)
PIN = 'e2d59cfd'
RED1 = ["SELFTEST FAIL L2: placeholders 'logs/bf-0NN.log, bf-85x and bf-086' read [0, 85, 86], not [86]",
        'SELFTEST FAIL: 4 of 5 arms']
CENSUS_RW = [("122 citations of a number outside the citing chain's span (114 in another span, 8 in no span)",
              "121 citations of a number outside the citing chain's span (114 in another span, 7 in no span)"),
             ('bf-26..50    0 ·  1  0\n', 'bf-26..50    0 ·  0  \n'),
             ("  bf-0  chain 42 (T's layer and BF5 over it) / T emits the layer (rows 510-511)  PREDICTIONS-T-LAYER.md:66  [body]  "
              "NO LOG  -\n", ''),
             ("== population: 7 distinct numbers in no span cited by a chain's own files: 0, 86, 304, 1063..1066",
              "== population: 6 distinct numbers in no span cited by a chain's own files: 86, 304, 1063..1066"),
             ('with a log 6, without 1;', 'with a log 6, without 0;')]
LATE_RW = [("  LIMIT T's layer and BF5 over it: 0\n", ''),
           ('  6 logs taken in 3 chains; 1 numbers a LIMIT in 1 chains', '  6 logs taken in 3 chains; 0 numbers a LIMIT in 0 chains')]
SAME = [('uncovered-937.out', 'uncovered-935.out'), ('headline-rows.out', 'headline-rows.out'), ('shim-937.out', 'shim-935.out'),
        ('census-selftest.out', 'census-selftest.out')]
R935 = 'run_935 (against row935): rc=1 last=[run_935: rc 1] files=10 same=6 differ=4 extra=0'
D935 = ['census-935.out', 'late-42.out', 'plants-935.out', 'score-935.out']
S935 = ['    > CL12  HOLDS (RECORDED FALSE)', '    > score_935: 12 of 13 HOLD; DIFFERS from RECORDED']
P935 = ['    > plant CL7              out/census-935.out                     flips - NOT AS NAMED',
        '    > plant CL12             out/late-42.out                        flips - NOT AS NAMED',
        '    > plants_935: 10 of 12 flip as named']
PLANT_OK = ['+run_935 (against row935): rc=0 last=[run_935: rc 0] files=10 same=10 differ=0 extra=0', '+regen_937: rc 1']
# RECORDED is the first run's reading (RESULTS-CHAIN-LOGS-937): PH12 FALSE as worded, because the plant restored the old ONE
# and kept the new L2 fixture, so the selftest reds in every stored run that stores it, not only in run_935's block.
RECORDED = dict(('PH%d' % i, 'HOLDS') for i in range(1, 14))
RECORDED['PH12'] = 'FALSE'


def rd(p):
    return open(p, encoding='utf-8').read() if os.path.exists(p) else ''


def git(*a):
    return subprocess.run(['git', '-C', ROOT] + list(a), capture_output=True, text=True).stdout


def doc_added():
    old = ast.get_docstring(ast.parse(git('show', '%s:./tools/chain_logs.py' % PIN)), clean=False) or ''
    new = ast.get_docstring(ast.parse(open(os.path.join(ROOT, 'tools', 'chain_logs.py'), encoding='utf-8').read()),
                            clean=False) or ''
    return [l[2:] for l in difflib.ndiff(old.splitlines(), new.splitlines()) if l.startswith('+ ')]


def changed(udiff_text):
    return [l for l in udiff_text.splitlines() if l[:1] in '+-' and not l.startswith(('+++', '---'))]


def rewrite(text, pairs):
    for a, b in pairs:
        if text.count(a) != 1:
            return None
        text = text.replace(a, b)
    return text


def block(lines, start_prefix):
    """the lines of a regen output after the summary line that starts with start_prefix"""
    k = next((i for i, l in enumerate(lines) if l.startswith(start_prefix)), None)
    return None if k is None else lines[k + 1:]


ADDED = doc_added()
SCORED = git('log', '-1', '--format=%H', '--', 'object-NEXT887/row937/regen-937.out').strip()[:8]


def verdicts(out):
    v = {}
    r1 = rd(os.path.join(HERE, 'red', 'selftest-red.out')).splitlines()
    v['PH1'] = r1 == RED1 and rd(os.path.join(HERE, 'red', 'selftest-red.rc')).strip() == 'rc=1'
    mut = rd(os.path.join(out, 'mutants-937.out')).splitlines()
    v['PH2'] = rd(os.path.join(out, 'selftest.out')) == 'SELFTEST PASS: 5 of 5 arms\n' and \
        mut[-1:] == ['row937_mutants: M1 reds L2 only and reads the 0 back']
    b, a = rd(os.path.join(HERE, 'red', 'shapes-before.out')).splitlines(), rd(os.path.join(HERE, 'shapes-after.out')).splitlines()
    ok3 = len(b) == 13 and len(a) > 8 and a[:3] == b[:3] and a[3:6] == [l.replace(' READ;', ' not read;') for l in b[3:6]]
    if ok3:
        n = int(b[6].split(': ')[1].split()[0])
        want_head = b[6].replace('%d *.md pages' % n, '%d *.md pages' % (n + 1)).split(':')[0:2]
        hits = a[7:-1]
        old = [l.replace(' READ;', ' not read;') for l in b[7:-1]]
        extra = [l for l in hits if l not in old]
        ok3 = a[6].split(':')[0:2] == want_head and all(l in hits for l in old) and extra and \
            all(l.startswith('  PREDICTIONS-CHAIN-LOGS-937.md:') for l in extra) and \
            all(' not read;' in l for l in hits) and a[-1] == 'shapes_937: rc 0'
    v['PH3'] = bool(ok3)
    v['PH4'] = rd(os.path.join(out, 'chain-logs-937.out')) == rd(os.path.join(NX, 'row935', 'chain-logs-935.out')) != ''
    want5 = rewrite(rd(os.path.join(NX, 'row935', 'census-935.out')), CENSUS_RW)
    v['PH5'] = want5 is not None and rd(os.path.join(out, 'census-937.out')) == want5
    want6 = rewrite(rd(os.path.join(NX, 'row935', 'late-42.out')), LATE_RW)
    v['PH6'] = want6 is not None and rd(os.path.join(out, 'late-42.out')) == want6
    v['PH7'] = all(rd(os.path.join(out, x)) == rd(os.path.join(NX, 'row935', y)) != '' for x, y in SAME)
    rg = rd(os.path.join(HERE, 'regen-937.out')).splitlines()
    b935 = block(rg, 'run_932 (against row932)') or []
    v['PH8'] = R935 in b935 and sorted(l.split('/')[-1] for l in b935 if l.startswith('  DIFFERS ')) == D935 and \
        all(l in b935 for l in S935 + P935)
    g9 = rd(os.path.join(HERE, 'red', 'guard-at-rule.out'))
    ch9 = changed(g9)
    want9 = ['-    31a33,37', '+    16a18,19'] + ['+    > ' + l for l in ADDED] + ['+    31a35,39', '-    42,43c48,51',
                                                                                  '+    42,43c50,53']
    v['PH9'] = len(ADDED) == 2 and ch9 == want9 and \
        'chain_guard --lines: 360 declared stage files, 0 changed since the scored sha 4a9626a6' in g9 and \
        'chain_guard --regen: regen_935 rc 0, stdout DIFFERS' in g9 and g9.rstrip().endswith('chain_guard: rc 1')
    r935 = rd(os.path.join(NX, 'row935', 'regen-935.out')).splitlines()
    k = next((i for i, l in enumerate(rg) if l.startswith('run_932 (against row932)')), None)
    ch10 = changed('\n'.join(difflib.unified_diff(r935[:-1], rg[:k + 1] if k is not None else [], n=0, lineterm='')))
    v['PH10'] = k is not None and r935[-1:] == ['regen_935: rc 0'] and ch10 == want9 and rg[-1:] == ['regen_937: rc 0']
    g11 = rd(os.path.join(HERE, 'guard-937.out')).splitlines()
    v['PH11'] = len(SCORED) == 8 and len(g11) == 3 and \
        g11[0].startswith('chain_guard --lines: 360 declared stage files, 0 changed since the scored sha %s ' % SCORED) and \
        g11[1].startswith('chain_guard --regen: regen_937 rc 0, stdout EQUALS') and g11[2] == 'chain_guard: rc 0'
    g12 = rd(os.path.join(HERE, 'red', 'guard-plant-old-one.out'))
    ch12 = changed(g12)
    blk = ['-' + l for l in b935]
    v['PH12'] = g12.rstrip().endswith('rc 1') and all(l in PLANT_OK for l in ch12 if l[0] == '+') and \
        all(l in blk for l in ch12 if l[0] == '-') and all(l in ch12 for l in PLANT_OK)
    g13 = rd(os.path.join(HERE, 'red', 'guard-rule-only.out'))
    v['PH13'] = 'chain_guard --regen: regen_935 rc 0, stdout EQUALS' in g13 and g13.rstrip().endswith('guard rc=0') and v['PH8']
    return {k: 'HOLDS' if ok else 'FALSE' for k, ok in v.items()}


def main():
    if len(sys.argv) != 2:
        print('usage: score_937.py OUT')
        return 2
    got = verdicts(sys.argv[1])
    for k in RECORDED:
        print('%-5s %-5s %s' % (k, got[k], '' if got[k] == RECORDED[k] else '(RECORDED %s)' % RECORDED[k]))
    g = rd(os.path.join(HERE, 'red', 'guard-plant-pre937-code.out'))
    ch = changed(g)
    b935 = ['-' + l for l in (block(rd(os.path.join(HERE, 'regen-937.out')).splitlines(), 'run_932 (against row932)') or [])]
    iso = g.rstrip().endswith('rc 1') and all(l in PLANT_OK for l in ch if l[0] == '+') and \
        all(l in b935 for l in ch if l[0] == '-') and all(l in ch for l in PLANT_OK)
    print('READ  (declared after PH12, not a prediction) the plant with the L2 fixture removed too reads PH12\'s text: %s'
          % ('yes' if iso else 'no'))
    print('score_937: %d of %d HOLD; %s' % (sum(x == 'HOLDS' for x in got.values()), len(got),
                                          'reproduces RECORDED' if got == RECORDED else 'DIFFERS from RECORDED'))
    return 0 if got == RECORDED else 1


if __name__ == '__main__':
    sys.exit(main())
