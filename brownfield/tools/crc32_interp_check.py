#!/usr/bin/env python3
"""crc32_interp_check.py — STATUS-vir row 553 (PREDICTIONS-T-CRC32 CT4): T's interpreter on crc32_z_V1's layer term against a
reference CRC-32 computed bit by bit.

usage: python3 -I tools/crc32_interp_check.py <llvm2s1.py> <object-CRC32 dir> [--mutate-entry N]
The table is read from crc32.h.upstream :5-57 (zlib's first table); the reflected polynomial is crc_table[128], derived from those
bytes, never typed. buf is region cap 0 (len cells), the table region cap 1000 (256 i32 cells). Lengths 0-20, three byte patterns,
initial crc in {0, 1, 0xffffffff, 2^32 + 5}. With --mutate-entry N, table[N] is XORed with 1 in the REGION only (the control).
Prints the counts and the first mismatches; exits 0 iff every run is done and equal (or, under --mutate-entry, iff any differs).
"""
import importlib.util
import os
import re
import sys


def main(argv):
    if len(argv) not in (3, 5):
        print(__doc__)
        return 2
    spec = importlib.util.spec_from_file_location('T', argv[1])
    T = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(T)
    od = argv[2]
    mut = int(argv[4]) if len(argv) == 5 and argv[3] == '--mutate-entry' else None
    h = open(os.path.join(od, 'crc32.h.upstream')).read().split('\n')
    table = [int(x, 16) for x in re.findall(r'0x[0-9a-f]+', '\n'.join(h[4:57]))]
    if len(table) != 256:
        raise SystemExit('table has %d entries' % len(table))
    poly = table[128]

    def ref(crc, data):
        c = (~crc) & 0xffffffff
        for b in data:
            c ^= b
            for _ in range(8):
                c = (c >> 1) ^ (poly if c & 1 else 0)
        return c ^ 0xffffffff
    prog = T.translate(open(os.path.join(od, 'crc32_z_V1.O0.ll')).read(), poison=False, layer=True, nodefault=True,
                       movechk=True)[0]
    rtab = list(table)
    if mut is not None:
        rtab[mut] ^= 1
    digits = [ord(c) for c in '123456789']
    pats = {'ramp': lambda n: [(37 * i + 11) % 256 for i in range(n)], 'ff': lambda n: [255] * n,
            'digits': lambda n: [digits[i % 9] for i in range(n)]}
    runs = eq = 0
    bad = []
    for n in range(21):
        for pn, pf in pats.items():
            data = pf(n)
            for crc in (0, 1, 0xffffffff, 2 ** 32 + 5):
                H = {j: data[j] for j in range(n)}
                H.update({1000 + j: rtab[j] for j in range(256)})
                r = T.interp(prog, {'crc': crc, 'buf': ('cap', 0), 'len': n, 'crc_table': ('cap', 1000)},
                             {'H': H, 'R': {0: n, 1000: 256}})
                runs += 1
                v = r[1] if r[0] == 'done' else None
                if isinstance(v, tuple):
                    v = v[-1]
                if r[0] == 'done' and v == ref(crc, data):
                    eq += 1
                elif len(bad) < 3:
                    bad.append((n, pn, crc, r[:2], ref(crc, data)))
    print('poly (crc_table[128]) = %#x; reference crc32(0, "123456789") = %#x' % (poly, ref(0, digits)))
    print('%s: %d runs, %d equal to the reference, %d not' % ('CONTROL table[%d]^1' % mut if mut is not None else 'CT4', runs, eq,
                                                              runs - eq))
    for b in bad:
        print('  n=%d %s crc=%#x: T %r, reference %#x' % b)
    ok = (eq == runs) if mut is None else (eq < runs)
    print('VERDICT: %s' % ('HOLDS' if ok else 'FAILS'))
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main(sys.argv))
