#!/usr/bin/env python3
"""headline_rows.py — STATUS-vir row 920: the POPULATION of proved chains, by construction. For every theorem in
HEADLINES-BROWNFIELD-X86.tsv and HEADLINES-BROWNFIELD-X86-HARDENED.tsv: the commit that ADDED its declaration's file (git log
--diff-filter=A, the oldest such commit), the STATUS row that commit's subject names (`row N`), and every chain tools/chain_logs.py
declares whose title's rows (`row N` or `rows A-B`) contain that row. A theorem whose row no declared chain covers is UNMEASURED.

usage: python3 -I tools/headline_rows.py [--selftest | --chains K]     (any cwd; runs git in this tree, reads the two tsvs and
  chain_logs.py)
  --chains K (row 921) reads only the first K declared chains' titles, so a stored run pinned at K reproduces its labels.

LIMITS (printed): a chain's row range covering a theorem's row is a LABEL, not a provenance record (it does not show the chain's
logs built that theorem); a file added before its theorem was (a rename, a later theorem in an old file) is attributed to the
file's first commit; a subject naming no row reads `?`.
--selftest: H1 a title `(row 745)` covers 745 only; H2 `(rows 734-740)` covers 734 and 740, not 733 or 741; H3 a subject's first
`row N` is the one read (`brownfield row 580b: …` reads 580).
"""
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
GIT = os.path.dirname(ROOT)
sys.path.insert(0, HERE)
import chain_logs  # noqa: E402

TSVS = ['HEADLINES-BROWNFIELD-X86.tsv', 'HEADLINES-BROWNFIELD-X86-HARDENED.tsv']
ROWS_RX = re.compile(r'\(.*?\brows? (\d+)(?:-(\d+))?\)')


def title_rows(title):
    m = ROWS_RX.search(title)
    if not m:
        return None
    a = int(m.group(1))
    return (a, int(m.group(2)) if m.group(2) else a)


def subject_row(subject):
    m = re.search(r'\brow (\d+)', subject)
    return int(m.group(1)) if m else None


def adding_commit(path):
    out = subprocess.run(['git', '-C', GIT, 'log', '--diff-filter=A', '--format=%h %s', '--', path],
                         capture_output=True, text=True, check=True).stdout.strip().splitlines()
    return out[-1] if out else None


def theorems():
    for tsv in TSVS:
        for line in open(os.path.join(ROOT, tsv), encoding='utf-8'):
            if line.startswith('#') or line.startswith('layer\t'):
                continue
            f = line.rstrip('\n').split('\t')
            yield tsv, f[1], f[2].rsplit(':', 1)[0]


def report(k=None):
    chains = [(t.split(' (')[0], title_rows(t)) for t, _, _ in chain_logs.CHAINS[:k]]
    n = unmeasured = 0
    per_row = {}
    for tsv, name, path in theorems():
        c = adding_commit(path)
        row = subject_row(c) if c else None
        cov = [t for t, rr in chains if rr and row is not None and rr[0] <= row <= rr[1]]
        n += 1
        if not cov:
            unmeasured += 1
            per_row.setdefault(row, []).append(name)
        print('%-11s %-32s row %-5s %-9s %s' % ('PLAIN' if tsv == TSVS[0] else 'HARDENED', name, row if row else '?',
                                               c.split()[0] if c else '-', ('MEASURED BY ' + '; '.join(cov)) if cov
                                               else 'UNMEASURED'))
    print('POPULATION %d theorems (%s); MEASURED %d; UNMEASURED %d' % (n, ' + '.join(TSVS), n - unmeasured, unmeasured))
    print('UNMEASURED by adding row: ' + ' · '.join('%s %d' % (r, len(v)) for r, v in sorted(per_row.items(),
                                                                                       key=lambda kv: kv[0] or 0)))
    print('LIMITS: a chain\'s row range covering a theorem\'s row is a label, not a provenance record; a file is attributed to')
    print('  its first commit; a subject naming no row reads ?.')


def selftest():
    fails = []
    r = title_rows('sudo trio hardened: D6, p1, versions, m2, grounded (row 745)')
    if r != (745, 745):
        fails.append('H1: (row 745) read %s' % (r,))
    r = title_rows('c-ares item 5 hardened (rows 734-740)')
    if r != (734, 740) or not (r[0] <= 734 <= r[1] and r[0] <= 740 <= r[1]) or r[0] <= 733 or 741 <= r[1]:
        fails.append('H2: (rows 734-740) read %s' % (r,))
    if subject_row('brownfield row 580b: Brownfield/S2B/X86Cv.lean') != 580:
        fails.append('H3: a 580b subject read %s' % subject_row('brownfield row 580b: …'))
    for f in fails:
        print('SELFTEST FAIL', f)
    print('SELFTEST %s: %d of 3 arms' % ('PASS' if not fails else 'FAIL', 3 - len(fails)))
    return 0 if not fails else 1


if __name__ == '__main__':
    if sys.argv[1:2] == ['--selftest']:
        sys.exit(selftest())
    if sys.argv[1:2] == ['--chains']:
        if len(sys.argv) != 3 or not sys.argv[2].isdigit() or not 1 <= int(sys.argv[2]) <= len(chain_logs.CHAINS):
            print('REFUSED: --chains takes one K in 1..%d' % len(chain_logs.CHAINS))
            sys.exit(5)
        report(int(sys.argv[2]))
        sys.exit(0)
    if sys.argv[1:]:
        print('REFUSED: unknown arguments %s' % sys.argv[1:])
        sys.exit(5)
    report()
