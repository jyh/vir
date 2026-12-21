#!/usr/bin/env python3
"""mk_headlines_steps.py [--check]: write HEADLINES-BROWNFIELD-STEPS.tsv, the list of step-count theorems (rows 992 to 1030): every column-0 theorem
in Brownfield/S2B/X86*Steps*.lean, control files (*Ctl*) apart, whose statement bounds the number of machine steps, `∃ … mm, mm ≤ BOUND ∧ …`. The
bound is read from the statement, whitespace flattened; nothing is typed. A theorem named `*_steps*` in such a file with no such bound is REFUSED, so
that a statement in another form is met and not skipped. With --check: exit 1 if the file on disk is not what this would write.
Run from brownfield/."""
import glob, re, sys

rows, odd = [], []
for f in sorted(glob.glob('Brownfield/S2B/X86*Steps*.lean')):
    if 'Ctl' in f:
        continue
    t = open(f, encoding='utf-8').read()
    for m in re.finditer(r'^theorem (\w+)(.*?):= by', t, re.M | re.S):
        name, stmt = m[1], ' '.join(m[2].split())
        b = re.search(r'∃ [^,]*\bmm, mm ≤ (.*?) ∧ ', stmt)
        line = t[:m.start()].count('\n') + 1
        if b:
            rows.append((name, f'brownfield/{f}:{line}', b[1]))
        elif re.search(r'_steps(_z)?$', name):
            odd.append(f'{f}:{line} {name}')
if odd or not rows:
    sys.exit(f'REFUSED: {len(rows)} rows; a step theorem in another form: {odd}')
out = ('# the step-count theorems of the x86 programs (rows 992 to 1030): how many machine steps a compiled call takes, at most '
       '(tools/mk_headlines_steps.py)\nlayer\tname\tdecl\tsearch\tbound\n'
       + ''.join(f'brownfield\t{n}\t{d}\tbrownfield\t{b}\n' for n, d, b in rows))
P = 'HEADLINES-BROWNFIELD-STEPS.tsv'
if sys.argv[1:] == ['--check']:
    same = open(P, encoding='utf-8').read() == out
    print(f'{P}: {len(rows)} rows,', 'as written' if same else 'DIFFERS from what the sources give')
    sys.exit(0 if same else 1)
open(P, 'w', encoding='utf-8').write(out)
print(f'{P}: {len(rows)} rows')
