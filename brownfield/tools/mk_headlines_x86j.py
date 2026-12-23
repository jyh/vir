#!/usr/bin/env python3
"""mk_headlines_x86j.py — STATUS-vir row 739 V4: regenerate HEADLINES-BROWNFIELD-X86-HARDENED.tsv, the hardened x86 headline list,
from `git grep` AT A COMMIT (never typed): every column-0 `theorem` whose name contains `x86j` under brownfield/Brownfield. The name
needle allows digits (`cares_p1_x86j_…`; a seat card). Prints the rows; writes the TSV only with --write.
usage: python3 -I tools/mk_headlines_x86j.py SHA [--write]   (run from brownfield/)"""
import os
import re
import subprocess
import sys

sha = sys.argv[1]
top = subprocess.run(['git', 'rev-parse', '--show-toplevel'], capture_output=True, text=True, check=True).stdout.strip()
full = subprocess.run(['git', '-C', top, 'rev-parse', '--short', sha], capture_output=True, text=True, check=True).stdout.strip()
out = subprocess.run(['git', '-C', top, 'grep', '-n', '-E', r'^theorem [A-Za-z0-9_]*x86j[A-Za-z0-9_]*', full, '--',
                      'brownfield/Brownfield'], capture_output=True, text=True)
if out.returncode not in (0, 1):
    raise SystemExit('git grep failed: ' + out.stderr)
rows = []
for line in out.stdout.splitlines():
    _, path, lno, text = line.split(':', 3)
    name = re.match(r'theorem ([A-Za-z0-9_]+)', text).group(1)
    rows.append(('brownfield', name, '%s:%s' % (path, lno), 'brownfield', 'git grep at %s' % full))
rows.sort(key=lambda r: r[1])
head = ('# the hardened brownfield x86 theorems (rows 734, 735, 738 and 739): every column-0 theorem whose name contains x86j under '
        'brownfield/Brownfield at %s (tools/mk_headlines_x86j.py)\nlayer\tname\tdecl\tsearch\tsource\n' % full)
body = ''.join('\t'.join(r) + '\n' for r in rows)
print(head + body, end='')
print('rows: %d' % len(rows), file=sys.stderr)
if '--write' in sys.argv:
    with open('HEADLINES-BROWNFIELD-X86-HARDENED.tsv', 'w', encoding='utf-8') as f:
        f.write(head + body)
