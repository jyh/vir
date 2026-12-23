#!/usr/bin/env python3
"""score_928.py — STATUS-vir row 928: the verdicts of PREDICTIONS-CHAIN-LOGS-928 (CS1-CS7, D1, Add. 1's LT1-LT9), derived from
the bytes run_928.sh writes into OUT, regen_928's stored output, row927's stored reports and the declared spans. The typed
values below are the PREDICTIONS' own (the chains, numbers, stages and totals they name), transcribed, never read from a run.

usage (from brownfield/): python3 -I -B object-NEXT887/row928/score_928.py OUT   (rc 0 iff the verdicts are RECORDED's)"""
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
BF = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, os.path.join(BF, 'tools'))
sys.dont_write_bytecode = True
import chain_logs as C  # noqa: E402
sys.path.insert(0, HERE)
import row928_mutants as M28  # noqa: E402

# LT7's population, from the lists the mutant script reads (never a typed count)
ANCHORS = len([1 for t, *_ in M28.R.MUTANTS if t == 'chain_logs.py']) + len([1 for t, *_ in M28.R18.MUTANTS
              if t == 'chain_logs.py']) + len(M28.R24.M) + len(M28.R27.T) + len(M28.N) + 1

R927 = os.path.join(BF, 'object-NEXT887', 'row927')
HIT = re.compile(r'^  bf-(\d+)  chain (\d+) \((.*?)\) / (.*?)  (\S+):(\d+)  \[(.*?)\]  (log|NO LOG)  (.*)$')
# LT1: chain title prefix -> (late numbers, the stage they join), as Add. 1 names them
MOVES = {'musl v1.1.2': ([1063, 1064, 1065, 1066], 'M C B R G'), 'adler plain S2B': ([304], '3'),
         'the probes through the proved compiler': ([86], 'land every a b (row 527)')}
TAKEN = ['  TAKEN musl v1.1.2: 1063..1066 (M C B R G)', '  TAKEN adler plain S2B: 304 (3)',
         '  TAKEN the probes through the proved compiler: 86 (land every a b (row 527))']
LIMITS = ['  LIMIT musl v1.1.2: 356..357', '  LIMIT musl M2, the agent fix: 356', '  LIMIT sudo p1 through the B chain: 350',
          '  LIMIT c-ares item 5 at x86: 383..385, 389', '  LIMIT the block stepper: 5, 7, 26']
RECORDED = {'CS1': 'HOLDS', 'CS2': 'FALSE', 'CS3': 'HOLDS', 'CS4': 'FALSE', 'CS5': 'FALSE', 'CS6': 'HOLDS', 'CS7': 'HOLDS',
            'D1': 'FALSE', 'LT1': 'HOLDS', 'LT2': 'HOLDS', 'LT3': 'HOLDS', 'LT4': 'HOLDS', 'LT5': 'HOLDS', 'LT6': 'FALSE',
            "LT6'": 'HOLDS', 'LT7': 'HOLDS', "LT7'": 'HOLDS', 'LT8': 'FALSE', "LT8'": 'HOLDS', 'LT9': 'HOLDS'}


def rd(p):
    return open(p, encoding='utf-8').read() if os.path.exists(p) else ''


def unruns(s):
    out = []
    for part in [p for p in s.split(', ') if p.strip()]:
        a, _, b = part.partition('..')
        out.extend(range(int(a), int(b or a) + 1))
    return out


def moved(lines):
    """the base report's lines with Add. 1's six moves applied"""
    out, cur = [], None
    for line in lines:
        if line.startswith('== '):
            cur = next((t for t in MOVES if line.startswith('== ' + t + ' (')), None)
            if cur:
                m = re.search(r', (\d+) attributed,', line)
                line = line[:m.start(1)] + str(int(m.group(1)) + len(MOVES[cur][0])) + line[m.end(1):]
        elif cur and line.startswith('  %-40s ' % MOVES[cur][1]):
            m = re.match(r'^(  .{40} )\s*(\d+)  (.*)$', line)
            if m:
                ns = unruns(m.group(3)) + MOVES[cur][0]
                line = '  %-40s %3d  %s' % (MOVES[cur][1], len(ns), C.runs(ns))
        out.append(line)
    return out


def block(limits, total):
    return [l for l in TAKEN[:1] + LIMITS[:2] + TAKEN[1:] + limits] + \
           ['  UNDECLARED (past a span end, cited, in no span, not in LATE): none', total]


def late_ok(base, new, limits, total, tiers=False):
    b, n = rd(base).splitlines(), rd(new).splitlines()
    want = moved(b)
    if tiers:
        want = [{'  TIER-2 ONLY the probes through the proved compiler: 61':
                 '  TIER-2 ONLY the probes through the proved compiler: 61, 86'}.get(l, l) for l in want]
        want = [l.replace('tier 2 alone owns 36 logs in 5 chains', 'tier 2 alone owns 42 logs in 7 chains') for l in want]
        i = want.index('  TIER-2 ONLY c-ares whole: 696..698, 722..725, 728..735, 738..740, 742..744')
        want.insert(i, '  TIER-2 ONLY musl v1.1.2: 1063..1066')
        want.insert(want.index('  TIER-2 ONLY crc32 S2B and its infrastructure: 221, 224..225'), '  TIER-2 ONLY adler plain S2B: 304')
    if not b or n[:len(want)] != want:
        return False
    tail = n[len(want):]
    return len(tail) == 3 + len(block(limits, total)) and tail[0].startswith('LATE (row 928):') and tail[3:] == block(limits, total)


def verdicts(out, regen, first):
    v = {}
    cen = rd(os.path.join(out, 'census-928.out'))
    hits = [HIT.match(l).groups() for l in cen.splitlines() if HIT.match(l)]
    by = {}
    for h in hits:
        by.setdefault(int(h[0]), []).append(h)
    pm = re.search(r'== population: (\d+) distinct', cen)
    pop = int(pm.group(1)) if pm else -1
    h86 = by.get(86, [])
    v['CS1'] = bool(h86) and all(h[1] == '24' and h[3] == 'land every a b (row 527)' and h[4] == 'RESULTS-TARGET-LANDALL.md'
                                 and h[6].startswith('add-') and h[7] == 'log' for h in h86)
    h304 = by.get(304, [])
    v['CS2'] = bool(h304) and all(h[1] == '20' and h[3] == '4' and h[4] == 'RESULTS-ADLER-X86.md' and h[6] == 'body'
                                  and h[7] == 'log' for h in h304)
    v['CS3'] = pop > 2
    v['CS4'] = any(all(k.startswith('next') for h in hs for k in h[6].split(',')) for hs in by.values())
    v['CS5'] = 'cited by two or more chains: 0' in cen
    rows = re.findall(r'^ +\d+ .{58} bf-\d+\.\.\d+ +(\d+) · +(\d+)', cen, re.M)
    v['CS6'] = len(rows) == 31 and sum(int(a) > 0 for a, _ in rows) >= 16
    v['CS7'] = 'CONTROLS: line-by-line reading = whole-file reading on every chain file: yes; every NO-SPAN log in ' \
               'uncovered_924\'s population: yes' in cen and cen.rstrip().endswith('census_928: rc 0')
    span = {i + 1: s for i, (_, s, _) in enumerate(C.CHAINS)}
    d1 = set((int(h[1]), n) for n, hs in by.items() for h in hs if h[7] == 'log' and not h[6].startswith('next'))
    d1p = set((c, n) for c, n in d1 if n > span[c][1])
    v['D1'] = bool(d1) and d1 == d1p
    v['LT1'] = late_ok(os.path.join(R927, 'default-31.out'), os.path.join(out, 'late-31.out'), LIMITS[2:],
                       '  6 logs taken in 3 chains; 11 numbers a LIMIT in 5 chains')
    lb = rd(os.path.join(out, 'late-31.out')).splitlines()
    k = next((i for i, l in enumerate(lb) if l.startswith('LATE (row 928):')), None)
    v['LT2'] = k is not None and lb[k + 3:] == block(LIMITS[2:], '  6 logs taken in 3 chains; 11 numbers a LIMIT in 5 chains')
    v['LT3'] = late_ok(os.path.join(R927, 'default-26.out'), os.path.join(out, 'late-26.out'), LIMITS[2:4],
                       '  6 logs taken in 3 chains; 8 numbers a LIMIT in 4 chains')
    v['LT4'] = late_ok(os.path.join(R927, 'tiers-next,add-31.out'), os.path.join(out, 'late-tiers-31.out'), LIMITS[2:],
                       '  6 logs taken in 3 chains; 11 numbers a LIMIT in 5 chains', tiers=True)
    ref = rd(os.path.join(out, 'refusals-928.out')).splitlines()
    mut = rd(os.path.join(out, 'mutants-928.out')).splitlines()
    v['LT5'] = ref == ['REFUSED: --late given twice', '[--late --late] rc=5',
                       "REFUSED: unknown argument '26' (usage: --selftest | --help | [--chains K] [--tiers T] [--late])",
                       '[--late 26] rc=5'] and any(l.startswith('LATE plant') and l.endswith('REFUSED as named') for l in mut)
    st_ok = rd(os.path.join(out, 'chain-logs-selftest.out')) == 'SELFTEST PASS: 5 of 5 arms\n'
    src = rd(os.path.join(BF, 'tools', 'chain_logs.py'))
    test = src[src.find('\ndef selftest():'):]
    v['LT6'] = st_ok and 'late_population(CHAINS, read_file)' in test        # as pinned: the clause on the declared chains
    v["LT6'"] = st_ok and 'late_population(fx, rdx)' in test                  # Add. 2: the clause on the fixture
    an = [l for l in mut if l.startswith('anchor ')]
    tot = re.search(r'^row928_mutants: (\d+) of (\d+) hold', '\n'.join(mut), re.M)
    v['LT7'] = sum('RED as named' in l for l in mut if l.startswith('chain_logs.py  N')) == 2 and len(an) == ANCHORS and \
        all(l.endswith('occurs 1') for l in an) and bool(tot) and tot.group(1) == tot.group(2)
    v["LT7'"] = v['LT7']                                                       # the same mutants, run on the remedied tool
    v['LT8'] = regen_ok(first)
    v["LT8'"] = regen_ok(regen)
    v['LT9'] = cen != '' and cen == rd(os.path.join(HERE, 'census-928.out'))
    return {k: 'HOLDS' if ok else 'FALSE' for k, ok in v.items()}


def regen_ok(path):
    """LT8: ten runs, each rc 0 with no extra file, only row927's help.out and refusals.out differ, the latter in one line"""
    rg = rd(path).splitlines()
    runs_ = [l for l in rg if re.match(r'^run_\d+ \(against ', l)]
    diffs = [l.split()[1] for l in rg if l.startswith('  DIFFERS ')]
    body = [l[4:] for l in rg if l.startswith('    ')]
    tier = "unknown argument '--tier' (usage: --selftest | --help | [--chains K] [--tiers T]"
    return len(runs_) == 10 and all(' rc=0 ' in l and l.endswith(' extra=0') for l in runs_) and \
        sorted(diffs) == ['row927/help.out', 'row927/refusals.out'] and rg[-1:] == ['regen_928: rc 0'] and \
        ('< REFUSED: ' + tier + ')') in body and ('> REFUSED: ' + tier + ' [--late])') in body and \
        sum(l.startswith(('< REFUSED', '> REFUSED')) for l in body) == 2


def main():
    if len(sys.argv) != 2:
        print('usage: score_928.py OUT')
        return 2
    got = verdicts(sys.argv[1], os.path.join(HERE, 'regen-928.out'), os.path.join(HERE, 'red', 'regen-928-first.out'))
    for k in RECORDED:
        print('%-4s %-5s %s' % (k, got[k], '' if got[k] == RECORDED[k] else '(RECORDED %s)' % RECORDED[k]))
    print('score_928: %d of %d HOLD; %s' % (sum(x == 'HOLDS' for x in got.values()), len(got),
                                          'reproduces RECORDED' if got == RECORDED else 'DIFFERS from RECORDED'))
    return 0 if got == RECORDED else 1


if __name__ == '__main__':
    sys.exit(main())
