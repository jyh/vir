#!/usr/bin/env python3
"""STATUS-vir row 996 (F10 of its non-author read): the premises of `adler32_x86_steps` are those of `adler_x86_reaches`, the same text.
Each theorem's binders, from its name to the `) :` before its conclusion, whitespace collapsed, are compared. The control compares
`adler_x86_reaches` with crc32_z's `crc32_x86_steps`, which must DIFFER (a comparison that cannot fail proves nothing).
usage (from brownfield/): python3 -I -B probes/steps2/premises_same.py      exit 0 iff EQUAL and the control DIFFERs
"""
import sys


def binders(path, name):
    s = open(path, encoding='utf-8').read()
    i = s.index(f'theorem {name} ')
    stmt = s[i:s.index(':=', i)]
    k = stmt.rindex(') :\n')
    return ' '.join(stmt[len(f'theorem {name} '):k + 1].split())


a = binders('Brownfield/S2B/TotalAv.lean', 'adler_x86_reaches')
b = binders('Brownfield/S2B/X86AvSteps.lean', 'adler32_x86_steps')
c = binders('Brownfield/S2B/X86CvSteps.lean', 'crc32_x86_steps')
same = a == b
control = a != c
print(f'adler_x86_reaches {len(a)} chars, adler32_x86_steps {len(b)} chars: {"EQUAL" if same else "DIFFER"}')
print(f'control, crc32_x86_steps {len(c)} chars: {"DIFFERS, as it must" if control else "EQUAL: the comparison is blind"}')
sys.exit(0 if same and control else 1)
