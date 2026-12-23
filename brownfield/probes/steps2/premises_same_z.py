#!/usr/bin/env python3
"""STATUS-vir row 1012 (PREDICTIONS-STEPS-STRLCPY-Z, ZN3): the premises of `strlcpy_x86_steps_z` are those of `strlcpy_x86_reaches`,
the same text. Each theorem's binders, from its name to the `) :` before its conclusion, whitespace collapsed, are compared (the rule
of premises_same.py, row 996, whose top-level code runs on import, so its 6-line `binders` is copied here, not imported).
Two controls, each of which must DIFFER (a comparison that cannot fail proves nothing; row 1009's read, F9, asked for the second):
  C1 another program's theorem, adler32_x86_steps;
  C2 the Z theorem's own binders with ONE binder removed (`(hLn : NoZ s fs L)`), a change of one premise.
usage (from brownfield/): python3 -I -B probes/steps2/premises_same_z.py      exit 0 iff EQUAL and both controls DIFFER
"""
import sys


def binders_of(s, name):
    i = s.index(f'theorem {name} ')
    stmt = s[i:s.index(':=', i)]
    k = stmt.rindex(') :\n')
    return ' '.join(stmt[len(f'theorem {name} '):k + 1].split())


def binders(path, name):
    return binders_of(open(path, encoding='utf-8').read(), name)


a = binders('Brownfield/S2B/TotalSv.lean', 'strlcpy_x86_reaches')
b = binders('Brownfield/S2B/X86SvStepsZ.lean', 'strlcpy_x86_steps_z')
c1 = binders('Brownfield/S2B/X86AvSteps.lean', 'adler32_x86_steps')
cut = ' (hLn : NoZ s fs L)'
assert b.count(cut) == 1, 'the binder C2 removes is not in the Z theorem once'
c2 = b.replace(cut, '')
same, k1, k2 = a == b, a != c1, a != c2
print(f'strlcpy_x86_reaches ({len(a)} chars) vs strlcpy_x86_steps_z ({len(b)} chars): {"EQUAL" if same else "DIFFER"}')
print(f'C1 vs adler32_x86_steps ({len(c1)} chars): {"DIFFER" if k1 else "EQUAL"}')
print(f'C2 vs the Z binders less one premise ({len(c2)} chars): {"DIFFER" if k2 else "EQUAL"}')
sys.exit(0 if same and k1 and k2 else 1)
