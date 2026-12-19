#!/usr/bin/env python3
"""cited.py [names]: every theorem that a results page of s4/ cites by name must be printed by km/Audit.lean, or be declared in DeflateAt.lean or RouterAt.lean,
which the runs elaborate whole. Exit 0 iff so. With `names`: print them, each with the file that declares it.
A name is a word in backquotes on a page s4/RESULTS-*.md that is the name, or the end of the name, of a theorem of these proofs' packages. A theorem that a page only
describes, or names in other marks, is not seen."""
import collections, os, re, sys
T = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..')
decl = collections.defaultdict(set)                 # last name part -> {(full name, file)}
for d in ('compiler', 'l1', 'l2', 'l3', 's3', 'k5', 'k7/K7', 'deflate', 'bridge', 's4'):
    for r, ds, fs in os.walk(f'{T}/{d}'):
        ds[:] = [x for x in ds if x not in ('.lake', 'logs', 'attempts', 'probes')]
        for f in fs:
            if f.endswith('.lean'):
                ns = []
                for l in open(f'{r}/{f}', encoding='utf-8'):
                    if m := re.match(r'namespace ([\w.]+)', l): ns.append(m[1])
                    elif (m := re.match(r'end ([\w.]+)', l)) and ns and ns[-1] == m[1]: ns.pop()
                    elif m := re.match(r'(?:private |protected )?(?:theorem|lemma) ([\w.₂₁]+)', l):
                        full = '.'.join(ns + [m[1]]); decl[full.split('.')[-1]].add((full, os.path.relpath(f'{r}/{f}', T)))
cites = collections.defaultdict(set)
for f in sorted(os.listdir(f'{T}/s4')):
    if f.startswith('RESULTS-') and f.endswith('.md'):
        for x in re.findall(r'`([A-Za-z][\w.₂₁]*)`', open(f'{T}/s4/{f}', encoding='utf-8').read()):
            for full, path in decl.get(x.split('.')[-1], ()):
                if full == x or full.endswith('.' + x):
                    cites[full, path].add(f)
rows = sorted((path, full) for full, path in cites)
if sys.argv[1:] == ['names']:
    for r in rows:
        print(*r, sep='\t')
    sys.exit(0)
printed = set(re.findall(r'^#print axioms (\S+)', open(f'{T}/km/Audit.lean', encoding='utf-8').read(), flags=re.M))
own = {full for path, full in rows if path in ('s4/DeflateAt.lean', 's4/RouterAt.lean')}
missing = [f'{full} ({path})' for path, full in rows if full not in printed and full not in own]
print(f'cited {len(rows)}: {len(own)} declared in the two s4 files, {len(rows) - len(own) - len(missing)} printed by km/Audit.lean, missing {len(missing)}', *missing, sep='\n  ')
sys.exit(1 if missing else 0)
