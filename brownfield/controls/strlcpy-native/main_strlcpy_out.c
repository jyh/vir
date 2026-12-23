/* STATUS-vir row 870 (PREDICTIONS-ORACLE-STRLCPY-OUT): main_strlcpy.c's harness (row 780, unchanged beside it) printing dst too.
 * stdin: lines "dsize Ld Ls b0 ... b(Ls-1)". src is a heap block of EXACTLY Ls bytes; dst a heap block of EXACTLY Ld bytes,
 * prefilled 0xAA (Ld = 0: no block, dst = NULL, which strlcpy must not touch: it writes only when dsize != 0).
 * stdout per line: strlcpy's return as an unsigned decimal, a space, then dst's Ld cells after the call as two-digit hex joined
 * by commas (`-` when Ld = 0). */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

size_t strlcpy(char *dst, const char *src, size_t dsize);

int main(void) {
    size_t dsize, ld, ls;
    while (scanf("%zu %zu %zu", &dsize, &ld, &ls) == 3) {
        char *src = malloc(ls ? ls : 1), *dst = ld ? malloc(ld) : NULL;
        if (src == NULL || (ld && dst == NULL)) {
            fprintf(stderr, "malloc returned NULL\n");
            return 3;
        }
        for (size_t j = 0; j < ls; j++) {
            unsigned b;
            if (scanf("%u", &b) != 1) {
                fprintf(stderr, "bad byte\n");
                return 2;
            }
            src[j] = (char)b;
        }
        if (ld)
            memset(dst, 0xAA, ld);
        printf("%zu ", strlcpy(dst, src, dsize));
        if (!ld)
            printf("-");
        for (size_t i = 0; i < ld; i++)
            printf("%s%02x", i ? "," : "", (unsigned char)dst[i]);
        printf("\n");
        free(src);
        free(dst);
    }
    return 0;
}
