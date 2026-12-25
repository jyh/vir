#!/usr/bin/env python3
"""score_927.py — STATUS-vir row 927: each verdict of PREDICTIONS-CHAIN-LOGS-927 derived from run_927's OUT, from forms_925's
own `report_under` (run here, in process), from the stored row926/chain-logs-926.out and from the stored regen-927.out (TL9).
usage (from brownfield/): python3 -I -B object-NEXT887/row927/score_927.py OUT   (rc 0 iff the verdicts are RECORDED's)"""
import inspect
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
BF = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, os.path.join(BF, 'tools'))
sys.path.insert(0, os.path.join(BF, 'object-NEXT887', 'row925'))
sys.dont_write_bytecode = True
import chain_logs as C  # noqa: E402
import forms_925 as F  # noqa: E402

# the verdicts RESULTS-CHAIN-LOGS-927 records (TL9 FALSE as written: run_916 against price916, see regen-927.out)
RECORDED = {'TL1': 'HOLDS', 'TL2': 'HOLDS', 'TL3': 'HOLDS', 'TL4': 'HOLDS', 'TL5': 'HOLDS', 'TL6': 'HOLDS', 'TL7': 'HOLDS',
            'TL8': 'HOLDS', 'TL9': 'FALSE', 'TL10': 'HOLDS'}
TS = {'next': ('next',), 'add': ('add',), 'next,add': ('next', 'add')}
STAGE = re.compile(r'^  (?!UNCITED |ABSENT  |WIDE    )(.{40}) +(\d+)  (.*)$')
# the predicted moves (the pin's TL4 and TL5): (chain title prefix, stage prefix, old n, new n)
TL4 = [('sudo D6 plain', '0b', 4, 3), ('sudo D6 plain', '2', 1, 2),
       ('the probes', 'stage A', 4, 2), ('the probes', 'land (row 518)', 5, 4), ('the probes', 'u32_add concrete', 14, 16),
       ('the probes', 'autoImplicit off', 0, 1),
       ('sudo p1', '0b', 5, 3), ('sudo p1', '1', 0, 1), ('sudo p1', '2', 1, 2), ('sudo p1', '4', 4, 2),
       ('sudo p1', 'item 5 at x86', 0, 2)]
TL5 = TL4 + [('adler32_z', 'safety triple', 12, 11, '93..103'), ('adler32_z', 'value 1, len 1', 6, 6, '105..110'),
             ('adler32_z', 'value 3, the NMAX', 2, 3, '115..117')]
T2ONLY = [('c-ares whole', '696..698, 722..725, 728..735, 738..740, 742..744'), ('sudo B1', '691..695'),
          ('sudo set_cmnd W twin', '898..903'), ('crc32 S2B and its infrastructure', '221, 224..225'),
          ('the probes through the proved compiler', '61')]


def rd(p):
    return open(p, encoding='utf-8').read()


def split(text):
    """(report part, TIERS block) of a tiered output"""
    i = text.find('\nTIERS ')
    return (text, '') if i < 0 else (text[:i + 1], text[i + 1:])


def diff(a, b):
    """[(chain title, line a, line b)] for the positional differences of two equal-length reports; None if lengths differ"""
    la, lb = a.split('\n'), b.split('\n')
    if len(la) != len(lb):
        return None
    out, title = [], None
    for x, y in zip(la, lb):
        if x.startswith('== '):
            title = x[3:]
        if x != y:
            out.append((title, x, y))
    return out


def moves_match(d, want):
    got = []
    for title, x, y in d:
        mx, my = STAGE.match(x), STAGE.match(y)
        if not (mx and my) or mx.group(1) != my.group(1):
            return False, 'not a stage line: %r' % x
        got.append((title, mx.group(1).strip(), int(mx.group(2)), int(my.group(2)), my.group(3)))
    if len(got) != len(want):
        return False, '%d lines differ, %d predicted' % (len(got), len(want))
    for g, w in zip(got, want):
        if not (g[0].startswith(w[0]) and g[1].startswith(w[1]) and g[2:4] == w[2:4] and (len(w) < 5 or g[4] == w[4])):
            return False, 'moved %s, predicted %s' % (g, w)
    return True, '%d stage lines, as predicted' % len(got)


def main(out):
    v, why = {}, {}
    sel = rd(os.path.join(out, 'chain-logs-selftest.out')).splitlines()
    v['TL1'] = sel == ['SELFTEST PASS: 5 of 5 arms']
    why['TL1'] = sel
    pats = ('HEADING', 'ADD_WORDS', 'NEXT_HEAD', 'BOLD_ADD', 'INLINE_ADD', 'NEXT_LABEL')
    v['TL2'] = inspect.getsource(C.pieces) == inspect.getsource(F.pieces) and \
        all(getattr(C, p).pattern == getattr(F, p).pattern for p in pats)
    tl3, moved = [], {}
    for k in (26, 31):
        dflt = rd(os.path.join(out, 'default-%d.out' % k))
        for t, ts in TS.items():
            tool = rd(os.path.join(out, 'tiers-%s-%d.out' % (t, k)))
            ru = F.report_under(ts, k)
            rep, block = split(tool)
            tl3.append(rep == ru and block.startswith('TIERS %s ' % t) and block.splitlines()[-2:] == C.TIERS_LIMITS)
            d = diff(dflt, rep)
            moved[(t, k)] = None if d is None else len(set(c for c, _, _ in d))
            if (t, k) == ('next,add', 26):
                v['TL4'], why['TL4'] = moves_match(d, TL4) if d is not None else (False, 'line counts differ')
            if (t, k) == ('next,add', 31):
                d5 = diff(rd(os.path.join(BF, 'object-NEXT887', 'row926', 'chain-logs-926.out')), rep)
                v['TL5'], why['TL5'] = moves_match(d5, TL5) if d5 is not None else (False, 'line counts differ')
            t2 = [l for l in block.splitlines() if l.startswith('  TIER-2 ONLY ')]
            tot = [l for l in block.splitlines() if l.startswith('  tier 2 alone owns ')]
            want = [] if t == 'next' else ['  TIER-2 ONLY %s: %s' % w for w in T2ONLY]
            wtot = '  tier 2 alone owns %d logs in %d chains' % ((0, 0) if t == 'next' else (36, 5))
            moved[('t2', t, k)] = t2 == want and len(tot) == 1 and tot[0].startswith(wtot + ' ')
    v['TL3'], why['TL3'] = all(tl3), '%d of 6' % sum(tl3)
    want6 = {('next', 26): 1, ('next', 31): 1, ('add', 26): 2, ('add', 31): 3, ('next,add', 26): 3, ('next,add', 31): 4}
    v['TL6'], why['TL6'] = all(moved[x] == n for x, n in want6.items()), {'%s@%d' % x: moved[x] for x in want6}
    v['TL7'] = all(moved[('t2', t, k)] for t in TS for k in (26, 31))
    ref = rd(os.path.join(out, 'refusals.out')).splitlines()
    cases, buf, ok8 = [], [], True
    for l in ref:
        m = re.match(r'^\[(.*)\] rc=(\d+)$', l)
        if m:
            cases.append((m.group(1), int(m.group(2)), buf))
            buf = []
        else:
            buf.append(l)
    for a, rc, lines in cases:
        if a == '--help':
            ok8 &= rc == 0 and not lines and rd(os.path.join(out, 'help.out')) == C.__doc__.rstrip('\n') + '\n'
        else:
            ok8 &= rc == 5 and len(lines) == 1 and lines[0].startswith('REFUSED:')
    ok8 &= [a for a, _, _ in cases] == ['--tiers slash', '--tiers comma', '--tiers next,next', '--tiers', '--tier next', '--help']
    ok8 &= rd(os.path.join(out, 'tiers-swapped-26.out')) == rd(os.path.join(out, 'tiers-next,add-26.out'))
    v['TL8'], why['TL8'] = ok8, '%d cases' % len(cases)
    reg = rd(os.path.join(HERE, 'regen-927.out')).splitlines()
    runs = [l for l in reg if re.match(r'^run_9\d\d: rc=', l)]
    v['TL9'] = len(runs) == 9 and all(re.search(r'rc=0 last=\[run_9\d\d: rc 0\] files=\d+ same=\d+ differ=0 extra=0$', l)
                                      for l in runs) and \
        'price917/chain-logs.out: SAME as run_916\'s' in reg and reg[-1] == 'regen_927: rc 0'
    why['TL9'] = '%d run lines; last %r' % (len(runs), reg[-1] if reg else None)
    mut = rd(os.path.join(out, 'mutants-927.out')).splitlines()
    v['TL10'] = sum(1 for l in mut if l.endswith('RED as named')) == 3 and \
        sum(1 for l in mut if l.startswith('anchor ') and l.endswith(' occurs 1')) == 6 and \
        mut[-1].startswith('row927_mutants: 9 of 9 hold')
    why['TL10'] = mut[-1] if mut else None
    got = {k: 'HOLDS' if v[k] else 'FALSE' for k in sorted(v, key=lambda s: int(s[2:]))}
    for k, x in got.items():
        print('%-5s %-6s %s' % (k, x, why.get(k, '')))
    print('score_927: %d of %d HOLD; %s' % (sum(1 for x in got.values() if x == 'HOLDS'), len(got),
                                            'RECORDED reproduced' if got == RECORDED else 'NOT the RECORDED verdicts'))
    return 0 if got == RECORDED else 1


if __name__ == '__main__':
    sys.exit(main(sys.argv[1]))
