/* STATUS-vir row 560 (PREDICTIONS-CRC32-NATIVE): the native harness for object-CRC32/crc32_z_V1.c (its own translation unit).
 * The table is zlib's own: crc32.h.upstream is included as committed, with the three names it needs defined (W, ARMCRC32_SOFT
 * and ARMPMULL undefined, so only crc_table is compiled). Reads cases from stdin, one a line: "<crc hex> <len> <bytes hex, or ->",
 * allocates buf at EXACTLY len bytes, and prints crc32_z_V1's result as 16 hex digits a line. With argv[1] == "mut", the table
 * passed is a writable copy with entry 1 XORed with 1 (CN4 (ii)). */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define local static
#define FAR
typedef unsigned z_crc_t;
#include "../../object-CRC32/crc32.h.upstream"

unsigned long crc32_z_V1(unsigned long crc, const unsigned char *buf, size_t len, const z_crc_t *crc_table);

int main(int argc, char **argv) {
    z_crc_t mtab[256];
    const z_crc_t *tab = crc_table;
    if (argc > 1 && strcmp(argv[1], "mut") == 0) {
        memcpy(mtab, crc_table, sizeof mtab);
        mtab[1] ^= 1;
        tab = mtab;
    }
    char line[256];
    while (fgets(line, sizeof line, stdin)) {
        unsigned long crc;
        size_t len;
        char hex[200];
        if (sscanf(line, "%lx %zu %199s", &crc, &len, hex) != 3) {
            fprintf(stderr, "bad case line\n");
            return 2;
        }
        unsigned char *buf = malloc(len);
        if (buf == NULL) {
            fprintf(stderr, "malloc(%zu) returned NULL\n", len);
            return 3;
        }
        for (size_t i = 0; i < len; i++) {
            unsigned v;
            if (sscanf(hex + 2 * i, "%2x", &v) != 1) {
                fprintf(stderr, "bad byte\n");
                return 2;
            }
            buf[i] = (unsigned char)v;
        }
        printf("%016lx\n", crc32_z_V1(crc, buf, len, tab));
        free(buf);
    }
    return 0;
}
