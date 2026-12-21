#!/usr/bin/env python3
"""axioms_census.py [REV]: the axioms of every theorem that the HEADLINES-BROWNFIELD-*.tsv lists name, read from the build logs at REV (default HEAD).
For each name: every log line `'NAMESPACE.name' depends on axioms: [...]` (or `does not depend on any axioms`) in brownfield/logs/bf-N.log; the log with
the largest N wins. Exit 0 iff every name is printed by some log and none has an axiom outside propext, Classical.choice and Quot.sound.
Limits: a name is matched by its last component, so two theorems of one name in two namespaces are read as one; the newest log answers for the theorem
as it was at that build (no source hash is compared); logs are read, nothing is built.
--selftest: a list with one name that no log prints, and one that a log prints with sorryAx, must both be refused."""
import re, subprocess, sys
from collections import Counter

STD = {'propext', 'Classical.choice', 'Quot.sound'}
LINE = re.compile(r"'([A-Za-z0-9_.']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)")


def git(*a, inp=None):
    return subprocess.run(['git', *a], input=inp, capture_output=True, check=True).stdout


def names_at(rev):
    out = []
    for f in git('ls-tree', '-r', '--name-only', '--full-tree', rev, 'brownfield/').decode().split('\n'):
        if re.fullmatch(r'brownfield/HEADLINES-BROWNFIELD-[A-Z0-9-]+\.tsv', f):
            rows = [r.split('\t') for r in git('show', f'{rev}:{f}').decode().split('\n') if r.strip() and not r.startswith('#')]
            i = rows[0].index('name')
            out += [(f.rsplit('/', 1)[1], r[i]) for r in rows[1:]]
    return out


def answers(rev):
    """last component of a name -> (build number, axioms) from the newest log that prints it; and every name printed with sorryAx"""
    logs = [f for f in git('ls-tree', '-r', '--name-only', '--full-tree', rev, 'brownfield/logs/').decode().split('\n') if re.search(r'/bf-\d+\.log$', f)]
    raw = git('cat-file', '--batch', inp=''.join(f'{rev}:{f}\n' for f in logs).encode())
    pos, seen, bad = 0, {}, set()
    for f in logs:
        n = int(re.search(r'bf-(\d+)', f)[1])
        q = raw.index(b'\n', pos)
        size = int(raw[pos:q].split()[-1])
        text = raw[q + 1:q + 1 + size].decode('utf-8', 'replace')
        pos = q + 1 + size + 1
        for m in LINE.finditer(text):
            short = m[1].rsplit('.', 1)[-1]
            ax = frozenset(a.strip() for a in (m[2] or '').split(',') if a.strip())
            if 'sorryAx' in ax:
                bad.add(short)
            if short not in seen or n > seen[short][0]:
                seen[short] = (n, ax)
    return seen, bad, len(logs)


def census(names, seen):
    unread = [x for x in names if x[1] not in seen]
    odd = [(f, n, sorted(seen[n][1] - STD), seen[n][0]) for f, n in names if n in seen and seen[n][1] - STD]
    return unread, odd


def main():
    self_test = '--selftest' in sys.argv
    rev = next((a for a in sys.argv[1:] if not a.startswith('--')), 'HEAD')
    seen, bad, nlogs = answers(rev)
    if self_test:
        b = next((x for x in sorted(bad) if 'sorryAx' in seen[x][1]), None)
        unread, odd = census([('plant', 'no_such_theorem_xyz'), ('plant', b)], seen)
        ok = b is not None and len(unread) == 1 and len(odd) == 1 and odd[0][2] == ['sorryAx']
        print(f'axioms_census --selftest: an unprinted name {"refused" if unread else "PASSED"}; {b} (sorryAx at bf-{seen[b][0] if b else "?"}) '
              f'{"refused" if odd else "PASSED"}:', 'ok' if ok else 'NOT ok')
        sys.exit(0 if ok else 1)
    names = names_at(rev)
    unread, odd = census(names, seen)
    for f, n in sorted(Counter(f for f, _ in names).items()):
        print(f'{f}: {n} theorems')
    for f, n in unread:
        print('NO LOG PRINTS', f, n)
    for f, n, ax, b in odd:
        print('BEYOND THE THREE', f, n, ax, f'bf-{b}')
    print(f'axioms_census at {git("rev-parse", "--short", rev).decode().strip()}: {len(names)} theorems, {nlogs} logs; '
          f'{len(names) - len(unread) - len(odd)} on propext, Classical.choice and Quot.sound at most; {len(unread)} unread, {len(odd)} beyond')
    sys.exit(0 if names and not unread and not odd else 1)


if __name__ == '__main__':
    main()
