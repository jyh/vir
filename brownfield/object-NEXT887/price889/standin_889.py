"""STATUS-vir row 889 (PRICE-MBEDTLS-PSK, no Lean): MEASUREMENT stand-ins for mbedTLS ssl_parse_server_psk_hint, in row 887's
form (standin_887.py): none is an object of record, each is named, each substitution must match exactly the stated number of
times. They measure what T refuses BEHIND the memory shape the price is about, one construct at a time.
  S1  G4 + G5 removed: the cursor `unsigned char **p` becomes a buffer and an index cell (`unsigned char *buf, long *pi`), so
      no pointer is read from data or written through a pointer. `end` stays a POINTER, so the bound check is still a
      relational compare of two pointers into one region (`icmp ugt ptr`): S1 isolates that construct.
  S2  S1 + `end` becomes an index (`long endi`), so the bound check is an integer compare. Signed `long` throughout, so the
      arithmetic is `nsw` and `endi - 2` / `endi - len` keep the pointer form's (non-wrapping) meaning on this box.
usage: python3 -I standin_889.py <src dir> <out dir>   (reads <src>/mbedtls_psk_hint_v27{0,2}.c, writes <out>/<name>__S{1,2}.c)"""
import os
import sys

SRC, OUT = sys.argv[1], sys.argv[2]

SIG_P = '                                      unsigned char **p,\n'
SIG_END = '                                      unsigned char *end )'
COMMON_S1 = [
    ('S1-sig', SIG_P, '                                      unsigned char *buf, long *pi,\n', 1),
    ('S1-read', '(*p)[0] << 8 | (*p)[1]', 'buf[*pi] << 8 | buf[*pi + 1]', 1),
    ('S1-adv2', '    *p += 2;\n', '    *pi += 2;\n', 1),
    ('S1-advlen', '    *p += len;\n', '    *pi += (long)len;\n', 1),
]
PLANS = {
    'mbedtls_psk_hint_v270': [
        ('S1 the cursor as a buffer + an index cell (G4, G5 removed); end still a pointer', COMMON_S1 + [
            ('S1-cmp', 'if( (*p) + len > end )', 'if( buf + *pi + len > end )', 1)]),
        ('S2 end as an index (the relational pointer compare removed)', [
            ('S2-sig', SIG_END, '                                      long endi )', 1),
            ('S2-cmp', 'if( buf + *pi + len > end )', 'if( *pi + (long)len > endi )', 1)]),
    ],
    'mbedtls_psk_hint_v272': [
        ('S1 the cursor as a buffer + an index cell (G4, G5 removed); end still a pointer', COMMON_S1 + [
            ('S1-cmp2', 'if( (*p) > end - 2 )', 'if( buf + *pi > end - 2 )', 1),
            ('S1-cmplen', 'if( (*p) > end - len )', 'if( buf + *pi > end - len )', 1)]),
        ('S2 end as an index (the relational pointer compare removed)', [
            ('S2-sig', SIG_END, '                                      long endi )', 1),
            ('S2-cmp2', 'if( buf + *pi > end - 2 )', 'if( *pi > endi - 2 )', 1),
            ('S2-cmplen', 'if( buf + *pi > end - len )', 'if( *pi > endi - (long)len )', 1)]),
    ],
}


def apply(src, subs):
    for why, old, new, n in subs:
        if src.count(old) != n:
            sys.exit(f'REFUSED: stand-in {why!r} matches {src.count(old)} times, not {n}')
        src = src.replace(old, new)
    return src


for name, steps in PLANS.items():
    src = open(os.path.join(SRC, name + '.c'), encoding='utf-8').read()
    for k, (label, subs) in enumerate(steps, start=1):
        src = apply(src, subs)
        p = os.path.join(OUT, f'{name}__S{k}.c')
        with open(p, 'x', encoding='utf-8') as f:
            f.write(f'/* STAND-IN, NOT AN OBJECT OF RECORD (row 889): {name} with S1..S{k}; S{k}: {label} */\n' + src)
        print(f'{name}__S{k}.c  {label}')
