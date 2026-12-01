#!/usr/bin/env python3
"""extract.py — STATUS-vir row 553: write crc32_z.c and crc32_z_V1.c from zlib's crc32.c and crc32.h (madler/zlib commit
a28e8d5acad59823917e4e556a87584a803ac15e). Refuses any other blob. Every kept line is the original's, byte for byte:
  crc32.h :5-57      the first table, `local const z_crc_t FAR crc_table[] = {...}` (256 entries)
  crc32.c :1559      crc32_z's signature (the `#if !defined(ARMCRC32) || defined(ARMCRC32_RT)` definition, not ARMCRC32_RT's)
  crc32.c :1561-1563, :1567-1570, :1823-1842   the body, with :1564-1566 (DYNAMIC_CRC_TABLE) and :1571-1822 (`#ifdef W`, the
                     braided path) dropped: zlib's own configuration when W is undefined (crc32.c :189-192, "If W is not
                     defined, then a braided calculation is not used"). This is C1.
  V1 (a declared change, like sudo's D5/D6): the table is a PARAMETER (`const z_crc_t FAR *crc_table`), not a global. This is C2.
usage: python3 -I extract.py <dir holding crc32.c.upstream and crc32.h.upstream>   (writes crc32_z.c, crc32_z_V1.c; refuses existing)
"""
import hashlib
import os
import sys

BLOBS = {'crc32.c.upstream': 'd8e452c77967', 'crc32.h.upstream': '3170de900b78'}
HEAD = ('/* ALTERED SOURCE (zlib licence clause 2): crc32_z ALONE, extracted by the vir seat (STATUS-vir row 553) by extract.py from\n'
        ' * zlib\'s crc32.c (blob d8e452c77967) and crc32.h (blob 3170de900b78), madler/zlib commit a28e8d5acad5 (*.upstream beside\n'
        ' * it). Changes: zutil.h/zconf.h names are plain typedefs below (z_crc_t is Z_U4 = unsigned, zconf.h :451-452); C1 drops\n'
        ' * DYNAMIC_CRC_TABLE and the `#ifdef W` braided path (zlib\'s configuration without W); %s Every other line is the\n'
        ' * original\'s, byte for byte. See LICENSE.zlib. Not the original software. */\n'
        '#include <stddef.h>\n'
        'typedef unsigned long uLong;\n'
        'typedef size_t z_size_t;\n'
        'typedef unsigned z_crc_t;\n'
        '#define Z_NULL 0\n'
        '#define ZEXPORT\n'
        '#define FAR\n'
        '#define local static\n\n')


def blob(data):
    return hashlib.sha1(b'blob %d\0' % len(data) + data).hexdigest()[:12]


def main(argv):
    if len(argv) != 2:
        print(__doc__)
        return 2
    src = {}
    for f, want in BLOBS.items():
        data = open(os.path.join(argv[1], f), 'rb').read()
        if blob(data) != want:
            raise SystemExit('%s: blob %s, not %s' % (f, blob(data), want))
        src[f] = data.decode('utf-8').split('\n')
    c, h = src['crc32.c.upstream'], src['crc32.h.upstream']

    def lines(L, a, b):
        return L[a - 1:b]
    if not h[4].startswith('local const z_crc_t FAR crc_table[] = {') or h[56].strip() != '0x2d02ef8d};':
        raise SystemExit('crc32.h :5-57 is not the first table')
    if not c[1558].startswith('uLong ZEXPORT crc32_z(') or c[1841] != '}' or c[1820] != '#endif /* W */':
        raise SystemExit('crc32.c lines are not where extract.py expects them')
    body = lines(c, 1561, 1563) + lines(c, 1567, 1570) + lines(c, 1823, 1842)
    table = lines(h, 5, 57)
    sig = c[1558]
    out0 = HEAD % 'the table stays a global.' + '\n'.join(table) + '\n\n' + sig + '\n' + '\n'.join(body) + '\n'
    sig1 = sig.replace('crc32_z(', 'crc32_z_V1(').replace('z_size_t len) {',
                                                          'z_size_t len,\n                    const z_crc_t FAR *crc_table) {')
    if sig1 == sig or 'crc_table) {' not in sig1:
        raise SystemExit('V1 signature edit did not apply')
    out1 = HEAD % 'C2 (V1) passes the table as a parameter.' + sig1 + '\n' + '\n'.join(body) + '\n'
    for name, text in (('crc32_z.c', out0), ('crc32_z_V1.c', out1)):
        open(os.path.join(argv[1], name), 'x', encoding='utf-8').write(text)
        print('wrote %s: %d lines' % (name, text.count('\n')))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
