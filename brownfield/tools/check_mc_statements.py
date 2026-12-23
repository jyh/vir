#!/usr/bin/env python3
"""check_mc_statements.py — row 536 (PREDICTIONS-T-MOVECHK MC7/MC9): the ported statements against the old ones, from a build log.

usage: check_mc_statements.py LOG      (rc 0 every pair equal after the map; 1 otherwise)
Reads the `#check` prints of attempts/MovechkStatement.lean (pp.fullNames) from LOG: a print starts at a line `Brownfield.<name> :`
or `Brownfield.MC.<name> :` and runs to the next such line or the end. Each MC print, with `Brownfield.MC.` -> `Brownfield.` and
`tl_adler_mc` -> `tl_adler`, must equal the old print of the same name. Control: the same comparison with the map's first rule
removed must DIFFER on every pair, so equality is not vacuous.
"""
import re
import sys

lines = open(sys.argv[1], encoding='utf-8', errors='replace').read().split('\n')
start = next(i for i, l in enumerate(lines) if l.startswith('Build completed successfully'))
prints, cur = {}, None
for l in lines[start + 1:]:
    m = re.match(r'^(Brownfield(?:\.MC)?\.[A-Za-z0-9_]+) :', l)
    if m:
        cur = m.group(1)
        prints[cur] = [l]
    elif cur and l.startswith('  '):
        prints[cur].append(l)
    elif cur:
        cur = None
bad = 0
names = sorted(n for n in prints if not n.startswith('Brownfield.MC.'))
for n in names:
    mc = 'Brownfield.MC.' + n[len('Brownfield.'):]
    old = '\n'.join(prints[n])
    new = '\n'.join(prints.get(mc, []))
    mapped = new.replace('Brownfield.MC.', 'Brownfield.').replace('tl_adler_mc', 'tl_adler')
    ctl = new.replace('tl_adler_mc', 'tl_adler')
    eq, ctl_eq = mapped == old, ctl == old
    bad += (not eq) + ctl_eq
    print('%s: %d lines; ported %s; control (map without the namespace rule) %s'
          % (n, len(prints[n]), 'EQUAL' if eq else 'DIFFERS', 'equal (VACUOUS)' if ctl_eq else 'differs'))
print('check_mc_statements: %d pairs; %d failures' % (len(names), bad))
sys.exit(1 if bad or not names else 0)
