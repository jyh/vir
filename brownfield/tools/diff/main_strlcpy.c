/* row 535 (PREDICTIONS-T-STRLCPY SL5): native strlcpy on stdin's inputs, one per line.
 * Line: D dsize slen b_0 .. b_{slen-1}   (each b in 1..255; src is those bytes and a NUL, in a buffer of exactly slen + 1)
 * dst is a buffer of D bytes, cell j preset to (7 j + 3) mod 256. Output per line: the return value, then dst's D bytes.
 * Built with -Dstrlcpy=bf_strlcpy beside object-STRLCPY/strlcpy.c, so libc's strlcpy (and its fortify macro) is never involved. */
#include <stdio.h>
#include <stdlib.h>
#include <stddef.h>

size_t strlcpy(char *dst, const char *src, size_t dsize);

int main(void) {
    size_t D, dsize, slen;
    while (scanf("%zu %zu %zu", &D, &dsize, &slen) == 3) {
        unsigned char *dst = malloc(D), *src = malloc(slen + 1);
        for (size_t j = 0; j < D; j++) dst[j] = (unsigned char)((7 * j + 3) % 256);
        for (size_t j = 0; j < slen; j++) { unsigned v; if (scanf("%u", &v) != 1) return 2; src[j] = (unsigned char)v; }
        src[slen] = 0;
        size_t r = strlcpy((char *)dst, (const char *)src, dsize);
        printf("%zu", r);
        for (size_t j = 0; j < D; j++) printf(" %u", dst[j]);
        printf("\n");
        free(dst);
        free(src);
    }
    return 0;
}
