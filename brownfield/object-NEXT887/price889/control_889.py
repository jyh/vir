"""STATUS-vir row 889, MP3: the two ORIGINALS' blocks in price889/reach.out must equal their blocks in ../reach-candidates.out,
byte for byte (a block = its `=== <file>` header line through the line before the next `===` or EOF).
usage (from price889/): python3 -I control_889.py   (rc 0 iff both blocks are equal; prints each block's size and verdict)"""
import sys


def blocks(path):
    out, cur = {}, None
    for line in open(path, encoding='utf-8'):
        if line.startswith('=== '):
            cur = line.split()[1]
            out[cur] = ''
        if cur is not None:
            out[cur] += line
    return out


new, old = blocks('reach.out'), blocks('../reach-candidates.out')
rc = 0
for name in ('mbedtls_psk_hint_v270.O0.ll', 'mbedtls_psk_hint_v272.O0.ll'):
    a, b = new.get(name), old.get(name)
    same = a is not None and a == b
    print('%-30s new %s B, old %s B: %s' % (name, len(a) if a else 'MISSING', len(b) if b else 'MISSING',
                                           'EQUAL' if same else 'DIFFER'))
    rc |= not same
sys.exit(rc)
