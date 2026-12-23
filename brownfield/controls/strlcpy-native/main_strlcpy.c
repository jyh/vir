/* STATUS-vir row 780 (PREDICTIONS-ORACLE-STRLCPY): the native harness for object-STRLCPY/strlcpy.c (its own translation unit).
 * stdin: lines "dsize Ld Ls b0 ... b(Ls-1)". src is a heap block of EXACTLY Ls bytes; dst a heap block of EXACTLY Ld bytes,
 * prefilled 0xAA (Ld = 0: no block, dst = NULL, which strlcpy must not touch: it writes only when dsize != 0).
 * stdout: strlcpy's return per line as an unsigned decimal. */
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
        printf("%zu\n", strlcpy(dst, src, dsize));
        free(src);
        free(dst);
    }
    return 0;
}
