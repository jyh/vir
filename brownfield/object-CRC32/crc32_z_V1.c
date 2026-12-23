/* ALTERED SOURCE (zlib licence clause 2): crc32_z ALONE, extracted by the vir seat (STATUS-vir row 553) by extract.py from
 * zlib's crc32.c (blob d8e452c77967) and crc32.h (blob 3170de900b78), madler/zlib commit a28e8d5acad5 (*.upstream beside
 * it). Changes: zutil.h/zconf.h names are plain typedefs below (z_crc_t is Z_U4 = unsigned, zconf.h :451-452); C1 drops
 * DYNAMIC_CRC_TABLE and the `#ifdef W` braided path (zlib's configuration without W); C2 (V1) passes the table as a parameter. Every other line is the
 * original's, byte for byte. See LICENSE.zlib. Not the original software. */
#include <stddef.h>
typedef unsigned long uLong;
typedef size_t z_size_t;
typedef unsigned z_crc_t;
#define Z_NULL 0
#define ZEXPORT
#define FAR
#define local static

uLong ZEXPORT crc32_z_V1(uLong crc, const unsigned char FAR *buf, z_size_t len,
                    const z_crc_t FAR *crc_table) {
    /* Return initial CRC, if requested. */
    if (buf == Z_NULL) return 0;


    /* Pre-condition the CRC */
    crc = (~crc) & 0xffffffff;

    /* Complete the computation of the CRC on any remaining bytes. */
    while (len >= 8) {
        len -= 8;
        crc = (crc >> 8) ^ crc_table[(crc ^ *buf++) & 0xff];
        crc = (crc >> 8) ^ crc_table[(crc ^ *buf++) & 0xff];
        crc = (crc >> 8) ^ crc_table[(crc ^ *buf++) & 0xff];
        crc = (crc >> 8) ^ crc_table[(crc ^ *buf++) & 0xff];
        crc = (crc >> 8) ^ crc_table[(crc ^ *buf++) & 0xff];
        crc = (crc >> 8) ^ crc_table[(crc ^ *buf++) & 0xff];
        crc = (crc >> 8) ^ crc_table[(crc ^ *buf++) & 0xff];
        crc = (crc >> 8) ^ crc_table[(crc ^ *buf++) & 0xff];
    }
    while (len) {
        len--;
        crc = (crc >> 8) ^ crc_table[(crc ^ *buf++) & 0xff];
    }

    /* Return the CRC, post-conditioned. */
    return crc ^ 0xffffffff;
}
