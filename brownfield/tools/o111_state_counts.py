#!/usr/bin/env python3
"""o111_state_counts.py — STATUS-vir row 784: the counts behind the O111 state page, read from git objects AT A SHA (never the
working tree), so a reader can reproduce each figure from the artifacts alone.

usage (from anywhere inside the vir repo):
  python3 -I brownfield/tools/o111_state_counts.py SHA                 # the edge counts
  python3 -I brownfield/tools/o111_state_counts.py SHA --list OUT.tsv  # also write the x86 headline list for harness/headline_apps.py

THE X86 POPULATION (row 776's, unchanged): every column-0 `theorem` whose name contains `x86` under brownfield/Brownfield
(`git grep` at the sha). A name runs to the first space, `(`, `:`, `{` or `[`, so primes and subscripts are kept
(`land_x86_proved'`); a needle of `[A-Za-z0-9_]+` cut that name and the harness refused the row as UNREADABLE. The closed
instances (`def …_closed_d4 := …`, `def …_main4 := …`) are `def`s, outside the population: they are the GROUNDS.
THE EDGE COUNTS: commits ahead of master; brownfield/RESULTS*.md; brownfield/logs/bf-N.log and those whose text contains
`saltbuild EXIT=0`; S2B/Typed*.lean files declaring a column-0 `theorem`/`lemma lift_ty…` (TypedS.lean, the shared layer,
declares none); RESULTS-ORACLE files; the theorems a build log reports `STMT-ID S3.B.G.compile_x86_noovf ⊒ <thm>: IDENTICAL`
for (G itself excluded); object*/ directories and their .ll files.
LIMITS: text needles over committed files; a log's EXIT line is counted, its module is not rebuilt; the STMT-ID count reads any
log (a red's log included), so it counts theorems whose statement was CHECKED identical, not theorems that built green.
CONTROL: at 0457cbe (the 12-05 page's sha) it prints that page's figures: 1,234 commits, 258 RESULTS, 695 logs, 322 EXIT=0,
24 typed files with lift_ty, 24 STMT-ID theorems; and the list at c284f6d has the page's 56 rows."""
import re
import subprocess
import sys


def main(argv):
    if not argv or argv[0].startswith('-'):
        print(__doc__)
        return 2
    sha, lst = argv[0], None
    if argv[1:2] == ['--list']:
        if len(argv) < 3 or not argv[2]:
            print('--list needs a path', file=sys.stderr)
            return 2
        lst = argv[2]
    elif argv[1:]:
        print('unknown arguments %r' % argv[1:], file=sys.stderr)
        return 2
    top = subprocess.run(['git', 'rev-parse', '--show-toplevel'], capture_output=True, text=True, check=True).stdout.strip()

    def g(*a, ok=(0,)):
        r = subprocess.run(['git', '-C', top] + list(a), capture_output=True, text=True)
        if r.returncode not in ok:
            raise SystemExit('git %s: rc %d %s' % (a[0], r.returncode, r.stderr))
        return r.stdout

    full = g('rev-parse', '--short=8', sha).strip()
    print('sha', full)
    print('commits ahead of master:', g('rev-list', '--count', 'master..' + full).strip())
    files = g('ls-tree', '-r', '--name-only', full, '--', 'brownfield').splitlines()
    print('RESULTS files (brownfield/RESULTS*.md):', sum(1 for f in files if re.fullmatch(r'brownfield/RESULTS[^/]*\.md', f)))
    logs = [f for f in files if re.fullmatch(r'brownfield/logs/bf-\d+\.log', f)]
    print('logged builds (brownfield/logs/bf-N.log):', len(logs))
    ex0 = [p.split(':', 1)[1] for p in g('grep', '-l', '-F', 'saltbuild EXIT=0', full, '--', 'brownfield/logs',
                                          ok=(0, 1)).splitlines()]
    print('  of them containing `saltbuild EXIT=0`:', sum(1 for p in ex0 if re.fullmatch(r'brownfield/logs/bf-\d+\.log', p)))
    typed = [f for f in files if re.fullmatch(r'brownfield/Brownfield/S2B/Typed[^/]*\.lean', f)]
    lifts = g('grep', '-l', '-E', r'^(theorem|lemma) lift_ty', full, '--', 'brownfield/Brownfield/S2B/Typed*.lean',
              ok=(0, 1)).splitlines()
    print('S2B/Typed*.lean files: %d, declaring a lift_ty lemma: %d' % (len(typed), len(lifts)))
    oracle = sorted(f.split('/')[-1] for f in files if re.fullmatch(r'brownfield/RESULTS-ORACLE-[^/]*\.md', f))
    print('RESULTS-ORACLE files: %d %s' % (len(oracle), ' '.join(oracle)))
    thm = set()
    for line in g('grep', '-h', '-F', 'IDENTICAL', full, '--', 'brownfield/logs', ok=(0, 1)).splitlines():
        m = re.search(r'STMT-ID S3\.B\.G\.compile_x86_noovf ⊒ (\S+): IDENTICAL', line)
        if m and m.group(1) != 'S3.B.G.compile_x86_noovf':
            thm.add(m.group(1))
    print('theorems with a STMT-ID line IDENTICAL to G (any log): %d' % len(thm))
    print('   ' + ' '.join(sorted(thm)))
    objs = sorted(set(f.split('/')[1] for f in files if re.match(r'brownfield/object[^/]*/', f)))
    lls = sum(1 for f in files if f.endswith('.ll') and re.match(r'brownfield/object', f))
    print('object dirs: %s; .ll files under them: %d' % (' '.join(objs), lls))
    out = g('grep', '-n', '-E', r'^theorem [A-Za-z0-9_]*x86', full, '--', 'brownfield/Brownfield', ok=(0, 1))
    rows = []
    for line in out.splitlines():
        _, path, lno, text = line.split(':', 3)
        name = re.match(r"theorem ([^\s(:{\[]+)", text).group(1)
        rows.append(('brownfield', name, '%s:%s' % (path, lno), 'brownfield', 'git grep at %s' % full))
    rows.sort(key=lambda r: r[1])
    nj = sum(1 for r in rows if 'x86j' in r[1])
    print('x86 headlines (column-0 theorem naming x86): %d, hardened (x86j) %d, other %d' % (len(rows), nj, len(rows) - nj))
    if lst:
        head = ('# STATUS-vir row 784: every column-0 theorem whose name contains x86 under brownfield/Brownfield at %s '
                '(brownfield/tools/o111_state_counts.py)\nlayer\tname\tdecl\tsearch\tsource\n' % full)
        with open(lst, 'w', encoding='utf-8') as f:
            f.write(head + ''.join('\t'.join(r) + '\n' for r in rows))
        print('list written: %d rows' % len(rows))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
