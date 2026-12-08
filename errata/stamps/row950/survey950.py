#!/usr/bin/env python3
"""Scratch survey (row 950, before predictions): time-shaped tokens in tracked .md at a rev, by shape and family."""
import re, subprocess, sys, collections, os

REPO = subprocess.run(['git', '-C', os.path.dirname(os.path.abspath(__file__)), 'rev-parse', '--show-toplevel'],
                      capture_output=True, check=True, text=True).stdout.strip()
REV = sys.argv[1] if len(sys.argv) > 1 else 'origin/master'

def git(*a):
    return subprocess.run(['git', '-C', REPO, *a], capture_output=True, check=True).stdout

files = [f for f in git('ls-tree', '-r', '--name-only', REV).decode().splitlines() if f.endswith('.md')]
SHAPES = {
    'tilde': re.compile(r'~\s?\d{1,2}:\d[0-9x]'),
    'decade': re.compile(r'(?<![0-9:])\d{1,2}:\dx(?![0-9A-Za-z])'),
    'tz': re.compile(r'(?<![0-9:])\d{1,2}:\d\d(?::\d\d)?\s*(?:PST|PDT|UTC)'),
    'kw': re.compile(r'(?i)\b(?:written|added|drafted|pinned|stamped|about|set)\b[^\n]{0,40}?(?<![0-9:])\d{1,2}:\d[0-9x]'),
    'any': re.compile(r'(?<![0-9:.])\d{1,2}:\d[0-9x](?::\d\d)?(?![0-9])'),
}
fam = lambda f: f.split('/')[0] if '/' in f else re.sub(r'[-_0-9]+.*$', '', f.rsplit('.', 1)[0])
cnt = collections.Counter()
ex = collections.defaultdict(list)
for f in files:
    txt = git('show', f'{REV}:{f}').decode('utf-8', 'replace')
    for n, line in enumerate(txt.split('\n'), 1):
        for k, rx in SHAPES.items():
            for m in rx.finditer(line):
                cnt[(fam(f), k)] += 1
                if len(ex[k]) < 6 and k != 'any':
                    ex[k].append(f'{f}:{n}: …{line[max(0,m.start()-50):m.end()+20]}…')
print(f'files {len(files)}')
fams = sorted({a for a, _ in cnt})
print('family'.ljust(22), *[k.rjust(7) for k in SHAPES])
for a in fams:
    print(a.ljust(22), *[str(cnt[(a, k)]).rjust(7) for k in SHAPES])
print('TOTAL'.ljust(22), *[str(sum(v for (a, kk), v in cnt.items() if kk == k)).rjust(7) for k in SHAPES])
for k, v in ex.items():
    print(f'--- {k}')
    for e in v:
        print('  ', e)
