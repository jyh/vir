/* main_d6.c: the native BATCH harness for STATUS-vir row 552 (PREDICTIONS-SUDO-D6-NATIVE). Links with unescape_packed.c (p1) or
 * unescape_packed_fixed.c (p2), built with -fsanitize=address -O0 -g.
 * usage: <binary> < cases      where each line of cases is `<k> <size> <hex of from's bytes, no spaces>` (an empty hex is allowed)
 * For each case: from is malloc'd at exactly Lf bytes and user_args at exactly size bytes, pre-filled with 0xAA; their address
 * ranges go to stderr (`RANGES from=<p>+<Lf> user_args=<p>+<size>`, for the runner's ASan classification); unescape_packed is
 * called once; stdout gets `R <i> UA|NULL|OTHER <hex of all size bytes of user_args>` (`-` when size is 0). */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

char *unescape_packed(char *user_args, size_t size, char *from, size_t k);

static int hexval(int c)
{
    if (c >= '0' && c <= '9') return c - '0';
    if (c >= 'a' && c <= 'f') return c - 'a' + 10;
    return -1;
}

int main(void)
{
    static char line[8192];
    unsigned long i = 0;
    while (fgets(line, sizeof line, stdin) != NULL) {
        size_t k, size;
        char hex[4096] = "";
        int n = sscanf(line, "%zu %zu %4095s", &k, &size, hex);
        if (n < 2)
            return 3;
        size_t hl = strlen(hex);
        if (hl % 2 != 0)
            return 3;
        size_t lf = hl / 2;
        char *from = malloc(lf), *ua = malloc(size);   /* exact sizes, 0 included: ASan sees one byte past either */
        if ((from == NULL && lf != 0) || (ua == NULL && size != 0))
            return 2;
        for (size_t j = 0; j < lf; j++) {
            int hi = hexval(hex[2 * j]), lo = hexval(hex[2 * j + 1]);
            if (hi < 0 || lo < 0)
                return 3;
            from[j] = (char)(hi * 16 + lo);
        }
        memset(ua, 0xAA, size);
        fprintf(stderr, "RANGES from=%p+%zu user_args=%p+%zu\n", (void *)from, lf, (void *)ua, size);
        char *r = unescape_packed(ua, size, from, k);
        printf("R %lu %s", i, r == NULL ? "NULL" : r == ua ? "UA" : "OTHER");
        if (size == 0)
            printf(" -");
        else {
            printf(" ");
            for (size_t j = 0; j < size; j++)
                printf("%02x", (unsigned char)ua[j]);
        }
        printf("\n");
        fflush(stdout);
        free(from);
        free(ua);
        i++;
    }
    return 0;
}
