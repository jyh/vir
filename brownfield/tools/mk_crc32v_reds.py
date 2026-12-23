#!/usr/bin/env python3
"""mk_crc32v_reds.py — STATUS-vir row 556 (PREDICTIONS-CRC32-VALUE CV8 (a)): write the table mutant, never by hand.

usage: python3 -I tools/mk_crc32v_reds.py      (run from brownfield/)
attempts/CrcSpecMutA.lean = Brownfield/CrcSpec.lean with its one import replaced by the body of Brownfield/Crc32Table.lean, in
which crc_table[1] (row 553's control entry) is XORed with 1. Every other line is CrcSpec's, byte for byte. Prints the line of
`theorem table_ok` in the mutant: CV8 (a) pins ONE error there and nowhere else. The output must not exist (opened 'x').
"""
import re
import sys


def main():
    spec = open('Brownfield/CrcSpec.lean').read()
    tab = open('Brownfield/Crc32Table.lean').read()
    vals = re.findall(r'0x[0-9a-f]{8}', tab)
    if len(vals) != 256:
        raise SystemExit('table has %d entries' % len(vals))
    old = vals[1]
    new = '0x%08x' % (int(old, 16) ^ 1)
    if tab.count(old) != 1:
        raise SystemExit('entry 1 (%s) is not unique in the table file' % old)
    mtab = tab.replace(old, new)
    imp = 'import Brownfield.Crc32Table\n'
    if spec.count(imp) != 1:
        raise SystemExit('the import line is not unique')
    head = '/- MUTANT (CV8 (a), tools/mk_crc32v_reds.py): crc_table[1] %s -> %s, the table inlined below. -/\n' % (old, new)
    out = head + spec.replace(imp, mtab)
    with open('attempts/CrcSpecMutA.lean', 'x') as f:
        f.write(out)
    lines = out.split('\n')
    tl = [i + 1 for i, s in enumerate(lines) if s.startswith('theorem table_ok')]
    if len(tl) != 1:
        raise SystemExit('table_ok found %d times' % len(tl))
    print('wrote attempts/CrcSpecMutA.lean: entry 1 %s -> %s; theorem table_ok at line %d of %d' % (old, new, tl[0], len(lines)))
    return 0


if __name__ == '__main__':
    sys.exit(main())
