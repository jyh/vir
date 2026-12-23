#!/usr/bin/env python3
"""census_928.py — STATUS-vir row 928 (RESULTS-CHAIN-LOGS-926 "Not measured here"): for every declared chain in
tools/chain_logs.py's CHAINS, the logs its OWN stage files cite that lie OUTSIDE its declared span, split into those inside
another chain's span (context: that chain may attribute them) and those in NO declared span (the population row 928 asks
about). Derived from the chain list, the stage files' text and logs/ only; no log number below is typed except in --selftest.

usage (from brownfield/): python3 -I -B object-NEXT887/row928/census_928.py [--selftest]

THE RULE (chain_logs's own citation rule, `C.cites`, line by line so each hit names its file and line):
- a stage file cites n when chain_logs.cites reads n in it (single names, ranges up to 60 wide, a wider range's two ends);
- n is OUTSIDE chain c when it is not in c's span; IN ANOTHER SPAN when some other declared chain's span holds it; else NO SPAN;
- each NO-SPAN hit prints its chain, stage, file:line, the piece kind of the citing text (chain_logs.pieces: body, next-*,
  add-*), whether logs/ holds it, and its header module (logged-build's file= or targets=).
CONTROLS (printed; any failure exits 1): the line-by-line reading equals chain_logs.cites over the whole file for every chain
file (a range never crosses a line); every NO-SPAN number with a log is in uncovered_924's population (logs in no span);
--selftest: a planted chain reads its in-span, other-span and no-span citations in their classes, and a mutant that treats
every outside number as NO SPAN is caught by the same comparison.
"""
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.dirname(HERE)), 'tools'))
sys.dont_write_bytecode = True
import chain_logs as C  # noqa: E402


def in_spans(n, chains, skip):
    return [i for i, (_, (a, b), _) in enumerate(chains) if i != skip and a <= n <= b]


def kind_at(text, lineno, n):
    """the chain_logs.pieces kinds on line `lineno` whose text cites n"""
    return sorted(set(k for i, k, p in C.pieces(text) if i == lineno and n in C.cites(p)))


def census(chains, read, spans=in_spans):
    """[(chain index, title, stage, file, lineno, n, 'other'|'none', [other chain indices], kinds)], line-reading mismatches"""
    hits, mismatch = [], []
    for ci, (title, (lo, hi), stages) in enumerate(chains):
        for stage, files in stages:
            for f in files:
                text = read(f)
                whole, by_line = C.cites(text), set()
                for ln, line in enumerate(text.split('\n'), 1):
                    ns = C.cites(line)
                    by_line |= ns
                    for n in sorted(ns):
                        if lo <= n <= hi:
                            continue
                        other = spans(n, chains, ci)
                        hits.append((ci, title, stage, f, ln, n, 'other' if other else 'none', other, kind_at(text, ln, n)))
                if by_line != whole:
                    mismatch.append(f)
    return hits, mismatch


def selftest():
    fails = []
    chains = [('P (plant)', (10, 12), [('s1', ['x']), ('s2', ['y'])]), ('Q (plant)', (20, 25), [('t', ['z'])])]
    texts = {'x': 'bf-10 bf-11\n**Next:** bf-15\n', 'y': 'bf-12 and bf-21..22\n## Addendum 1\nbf-15 again\n', 'z': 'bf-20 bf-25'}
    hits, mm = census(chains, texts.get)
    got = sorted((h[1].split(' ')[0], h[2], h[5], h[6], tuple(h[7]), tuple(h[8])) for h in hits)
    want = sorted([('P', 's1', 15, 'none', (), ('next-label',)), ('P', 's2', 21, 'other', (1,), ('body',)),
                   ('P', 's2', 22, 'other', (1,), ('body',)), ('P', 's2', 15, 'none', (), ('add-section',))])
    if got != want or mm:
        fails.append('S1: the plant read %s (mismatch %s), not %s' % (got, mm, want))
    # S2: the mutant (every outside number NO SPAN) must read differently on the same plant
    mhits, _ = census(chains, texts.get, spans=lambda n, chains, skip: [])
    if sorted((h[5], h[6]) for h in mhits) == sorted((h[5], h[6]) for h in hits):
        fails.append('S2: the all-NO-SPAN mutant read the plant as the rule does')
    for f in fails:
        print('SELFTEST FAIL', f)
    print('SELFTEST %s: %d of 2 arms' % ('PASS' if not fails else 'FAIL', 2 - len(fails)))
    return 1 if fails else 0


def main():
    args = sys.argv[1:]
    if args[:1] == ['--chains']:   # row 929 (PREDICTIONS-CHAIN-LOGS-929): truncate C.CHAINS to its first K before any read
        if len(args) < 2 or not args[1].isdigit() or not 1 <= int(args[1]) <= len(C.CHAINS):
            print('census_928: --chains takes one K in 1..%d' % len(C.CHAINS))
            return 5
        del C.CHAINS[int(args[1]):]
        args = args[2:]
    if args == ['--selftest']:
        return selftest()
    if args:
        print('usage: census_928.py [--chains K] [--selftest]')
        return 5
    chains = C.CHAINS
    hits, mismatch = census(chains, C.read_file)
    have = sorted(int(m.group(1)) for m in (re.match(r'bf-(\d+)\.log$', x) for x in os.listdir(C.LOGS)) if m)
    cov = set()
    for _, (a, b), _ in chains:
        cov.update(range(a, b + 1))
    uncovered = set(n for n in have if n not in cov)
    rc = 0
    print('census_928: %d chains, %d chain files; %d citations of a number outside the citing chain\'s span (%d in another span,'
          ' %d in no span)' % (len(chains), len(set(f for _, _, st in chains for _, fs in st for f in fs)), len(hits),
                               sum(h[6] == 'other' for h in hits), sum(h[6] == 'none' for h in hits)))
    print('== per chain: outside its span (distinct numbers): in another span · in no span')
    for ci, (title, span, _) in enumerate(chains):
        o = sorted(set(h[5] for h in hits if h[0] == ci and h[6] == 'other'))
        z = sorted(set(h[5] for h in hits if h[0] == ci and h[6] == 'none'))
        print('  %2d %-58s bf-%d..%d  %3d · %2d  %s' % (ci + 1, title.split(' (')[0][:58], span[0], span[1], len(o), len(z),
                                                       C.runs(z)))
    print('== NO SPAN: every citation (chain, stage, file:line, piece kinds, log, header module)')
    for ci, title, stage, f, ln, n, cls, _, kinds in hits:
        if cls != 'none':
            continue
        mod = C.header_module(n) if C.exists(n) else '-'
        print('  bf-%d  chain %d (%s) / %s  %s:%d  [%s]  %s  %s' % (
            n, ci + 1, title.split(' (')[0], stage, f, ln, ','.join(kinds), 'log' if C.exists(n) else 'NO LOG', mod))
    pop = sorted(set(h[5] for h in hits if h[6] == 'none'))
    with_log = [n for n in pop if C.exists(n)]
    print('== population: %d distinct numbers in no span cited by a chain\'s own files: %s' % (len(pop), C.runs(pop)))
    print('   with a log %d, without %d; of the %d logs in no span (uncovered_924\'s reading), cited by some chain file: %d'
          % (len(with_log), len(pop) - len(with_log), len(uncovered), len(with_log)))
    owners = {}
    for h in hits:
        if h[6] == 'none':
            owners.setdefault(h[5], set()).add(h[0] + 1)
    multi = sorted(n for n, cs in owners.items() if len(cs) > 1)
    print('   cited by two or more chains: %d%s' % (len(multi), (': ' + '; '.join('bf-%d by %s' % (
        n, ','.join(str(c) for c in sorted(owners[n]))) for n in multi)) if multi else ''))
    bad = [n for n in with_log if n not in uncovered]
    if mismatch or bad:
        rc = 1
    print('CONTROLS: line-by-line reading = whole-file reading on every chain file: %s; every NO-SPAN log in uncovered_924\'s '
          'population: %s' % ('yes' if not mismatch else 'NO (%s)' % mismatch[:3], 'yes' if not bad else 'NO (%s)' % bad))
    print('census_928: rc %d' % rc)
    return rc


if __name__ == '__main__':
    sys.exit(main())
