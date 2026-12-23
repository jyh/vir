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


# STATUS-vir row 1009: the same check for strlcpy with `strlcpy` as the one argument (control: adler32_x86_steps); no argument: adler's.
PAIRS = {
    'adler': (('Brownfield/S2B/TotalAv.lean', 'adler_x86_reaches'), ('Brownfield/S2B/X86AvSteps.lean', 'adler32_x86_steps'),
              ('Brownfield/S2B/X86CvSteps.lean', 'crc32_x86_steps')),
    'strlcpy': (('Brownfield/S2B/TotalSv.lean', 'strlcpy_x86_reaches'), ('Brownfield/S2B/X86SvSteps.lean', 'strlcpy_x86_steps'),
                ('Brownfield/S2B/X86AvSteps.lean', 'adler32_x86_steps')),
    # STATUS-vir row 1017 (F2 of its non-author read: mk_uj_steps.py's own comparison reads one string twice): the FILES compared.
    'unesc': (('Brownfield/S2B/TotalUj.lean', 'unesc_x86j_reaches'), ('Brownfield/S2B/X86UjSteps.lean', 'unesc_x86j_steps'),
              ('Brownfield/S2B/X86DnSteps.lean', 'dn_x86j_steps')),
    # STATUS-vir rows 1020-1022 (F1 of their non-author read: mk_kj_steps.py's comparison reads one string twice, as row 1017's
    # F2): the FILES compared; each control is a NEAR MISS, the program's own value theorem (the same binders but the room's two).
    'cares': (('Brownfield/S2B/TotalKj.lean', 'cares_count_x86j_value_reaches'), ('Brownfield/S2B/X86KjSteps.lean', 'cares_count_x86j_steps'),
              ('Brownfield/S2B/X86Kj.lean', 'cares_count_x86j_value')),
    'cares-plain': (('Brownfield/S2B/TotalKv.lean', 'cares_count_x86_value_reaches'), ('Brownfield/S2B/X86KvSteps.lean', 'cares_count_x86_steps'),
                    ('Brownfield/S2B/X86Kv.lean', 'cares_count_x86_value')),
    'a1': (('Brownfield/S2B/TotalKA1j.lean', 'cares_count_a1_x86j_value_reaches'), ('Brownfield/S2B/X86KA1jSteps.lean', 'cares_count_a1_x86j_steps'),
           ('Brownfield/S2B/X86KA1j.lean', 'cares_count_a1_x86j_value')),
    # STATUS-vir row 1025: adler32_z's hardened term; the near miss is its value theorem (the same binders but the room's two).
    'adler-j': (('Brownfield/S2B/TotalAvj.lean', 'adler_x86j_reaches'), ('Brownfield/S2B/X86AvjSteps.lean', 'adler32_x86j_steps'),
                ('Brownfield/S2B/X86Avj.lean', 'adler_x86j')),
    # STATUS-vir row 1026: crc32_z's hardened term; the near miss is its value theorem.
    'crc-j': (('Brownfield/S2B/TotalCvj.lean', 'crc32_x86j_reaches'), ('Brownfield/S2B/X86CvjSteps.lean', 'crc32_x86j_steps'),
              ('Brownfield/S2B/X86Cvj.lean', 'crc32_x86j')),
    # STATUS-vir row 1024 (PREDICTIONS-STEPS-CARES-Z, NZ3): c-ares's bound in z on exactly row 1020's premises; the near miss is
    # the value theorem, as for 'cares'.
    'cares-z': (('Brownfield/S2B/X86KjSteps.lean', 'cares_count_x86j_steps'), ('Brownfield/S2B/X86KjStepsZ.lean', 'cares_count_x86j_steps_z'),
                ('Brownfield/S2B/X86Kj.lean', 'cares_count_x86j_value')),
    # STATUS-vir rows 1029 and 1030 (PREDICTIONS-STEPS-CARES-PA-Z): the plain term's and agent A1's bounds in z; near misses as theirs.
    'plain-z': (('Brownfield/S2B/X86KvSteps.lean', 'cares_count_x86_steps'), ('Brownfield/S2B/X86KvStepsZ.lean', 'cares_count_x86_steps_z'),
                ('Brownfield/S2B/X86Kv.lean', 'cares_count_x86_value')),
    'a1-z': (('Brownfield/S2B/X86KA1jSteps.lean', 'cares_count_a1_x86j_steps'), ('Brownfield/S2B/X86KA1jStepsZ.lean', 'cares_count_a1_x86j_steps_z'),
             ('Brownfield/S2B/X86KA1j.lean', 'cares_count_a1_x86j_value')),
}
(fa, na), (fb, nb), (fc, nc) = PAIRS[sys.argv[1] if len(sys.argv) > 1 else 'adler']
a = binders(fa, na)
b = binders(fb, nb)
c = binders(fc, nc)
same = a == b
control = a != c
print(f'{na} {len(a)} chars, {nb} {len(b)} chars: {"EQUAL" if same else "DIFFER"}')
print(f'control, {nc} {len(c)} chars: {"DIFFERS, as it must" if control else "EQUAL: the comparison is blind"}')
sys.exit(0 if same and control else 1)
