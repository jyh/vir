#!/usr/bin/env python3
"""axioms_census.py [-v] [REV]: the axioms of every theorem that the HEADLINES-BROWNFIELD-*.tsv lists name, read from the build logs at REV (default HEAD).
For each name: every log line `'NAMESPACE.name' depends on axioms: [...]` (or `does not depend on any axioms`) in brownfield/logs/bf-N.log, in GREEN logs only:
those whose last `saltbuild EXIT=` is 0. (A theorem whose proof FAILED can print "does not depend on any axioms".) The green log with the largest N wins. Exit 0
iff every name is printed by some green log and none has an axiom outside propext, Classical.choice and Quot.sound. -v prints each name with its log.
Limits: a name is matched by its last component, so two theorems of one name in two namespaces are read as one; the newest green log answers for the theorem
as it was at that build (no source hash is compared); logs are read, nothing is built.
--selftest: made-up logs. A name no log prints, one that a green log prints with sorryAx, and one that only a red log prints are refused; a name that a
newer red log prints with no axioms is answered by the older green one."""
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


def logs_at(rev):
    logs = [f for f in git('ls-tree', '-r', '--name-only', '--full-tree', rev, 'brownfield/logs/').decode().split('\n') if re.search(r'/bf-\d+\.log$', f)]
    raw = git('cat-file', '--batch', inp=''.join(f'{rev}:{f}\n' for f in logs).encode())
    pos = 0
    for f in logs:
        q = raw.index(b'\n', pos)
        size = int(raw[pos:q].split()[-1])
        yield int(re.search(r'bf-(\d+)', f)[1]), raw[q + 1:q + 1 + size].decode('utf-8', 'replace')
        pos = q + 1 + size + 1


def answers(logs):
    """last component of a name -> (build number, axioms), from the newest green log that prints it; and the numbers of logs and of green ones"""
    seen, n, green = {}, 0, 0
    for b, text in logs:
        n += 1
        ends = re.findall(r'^saltbuild EXIT=(\d+)', text, re.M)
        if not ends or ends[-1] != '0':
            continue
        green += 1
        for m in LINE.finditer(text):
            short = m[1].rsplit('.', 1)[-1]
            if short not in seen or b > seen[short][0]:
                seen[short] = (b, frozenset(a.strip() for a in (m[2] or '').split(',') if a.strip()))
    return seen, n, green


def census(names, seen):
    unread = [x for x in names if x[1] not in seen]
    odd = [(f, n, sorted(seen[n][1] - STD), seen[n][0]) for f, n in names if n in seen and seen[n][1] - STD]
    return unread, odd


def selftest():
    G, R = 'saltbuild EXIT=0\n', 'saltbuild EXIT=1\n'
    seen, n, green = answers([(1, "'N.a' depends on axioms: [propext,\n Quot.sound]\n" + G), (2, "'N.a' does not depend on any axioms\n" + R),
                              (3, "'N.b' depends on axioms: [propext, sorryAx]\n" + G), (4, "'N.c' does not depend on any axioms\n" + R),
                              (5, "'N.c' does not depend on any axioms\n")])
    unread, odd = census([('l', x) for x in ('a', 'b', 'c', 'd')], seen)
    ok = (n, green) == (5, 2) and seen['a'] == (1, {'propext', 'Quot.sound'}) and [x for _, x in unread] == ['c', 'd'] and [(x[1], x[2]) for x in odd] == [('b', ['sorryAx'])]
    print('axioms_census --selftest:', 'ok' if ok else f'NOT ok: {seen} {unread} {odd}')
    return 0 if ok else 1


def main():
    if '--selftest' in sys.argv:
        return selftest()
    rev = next((a for a in sys.argv[1:] if not a.startswith('-')), 'HEAD')
    seen, n, green = answers(logs_at(rev))
    names = names_at(rev)
    unread, odd = census(names, seen)
    for f, k in sorted(Counter(f for f, _ in names).items()):
        print(f'{f}: {k} theorems')
    if '-v' in sys.argv:
        for f, x in names:
            if x in seen:
                print(f'  {x} bf-{seen[x][0]} [{", ".join(sorted(seen[x][1]))}]')
    for f, x in unread:
        print('NO GREEN LOG PRINTS', f, x)
    for f, x, ax, b in odd:
        print('BEYOND THE THREE', f, x, ax, f'bf-{b}')
    print(f'axioms_census at {git("rev-parse", "--short", rev).decode().strip()}: {len(names)} theorems, {n} logs, {green} of them green; '
          f'{len(names) - len(unread) - len(odd)} on propext, Classical.choice and Quot.sound at most; {len(unread)} unread, {len(odd)} beyond')
    return 0 if names and not unread and not odd else 1


if __name__ == '__main__':
    sys.exit(main())
