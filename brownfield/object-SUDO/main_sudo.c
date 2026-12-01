/* main_sudo.c: the native harness for STATUS-vir row 541 (PREDICTIONS-SUDO-INTAKE SI4). Links with one of unescape_one.c,
 * unescape_one_fixed.c, unescape_one_m1.c or unescape_one_m2.c, built with -fsanitize=address -O0.
 * usage: <binary> W0|W1|W2|W3
 * Each witness mallocs from at exactly Lf bytes and user_args at exactly size bytes, prints both address ranges on stderr
 * (the runner names an ASan report's allocation from them), calls unescape_one once, and prints the result on stdout as
 * `RESULT NULL` or `RESULT <hex of user_args's bytes up to and including its first NUL>`. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

char *unescape_one(char *user_args, size_t size, char *from);

static const struct { const char *name; const char *bytes; size_t lf, size; } W[] = {
    {"W0", "x\\yz\0", 5, 5},        /* control: x \ y z NUL */
    {"W1", "\\\0", 2, 2},           /* the CVE's shape: \ NUL */
    {"W2", "\\\0AAAAA", 7, 2},      /* bytes after the NUL, as sudo's contiguous argv */
    {"W3", "a\0", 2, 1},            /* the caller's sizing dropped: size < strlen + 1 */
};

int main(int argc, char **argv)
{
    for (size_t w = 0; argc == 2 && w < sizeof W / sizeof W[0]; w++) {
        if (strcmp(argv[1], W[w].name) != 0)
            continue;
        char *from = malloc(W[w].lf), *ua = malloc(W[w].size);
        if (from == NULL || ua == NULL)
            return 2;
        memcpy(from, W[w].bytes, W[w].lf);
        fprintf(stderr, "RANGES from=%p+%zu user_args=%p+%zu\n", (void *)from, W[w].lf, (void *)ua, W[w].size);
        char *r = unescape_one(ua, W[w].size, from);
        if (r == NULL) {
            printf("RESULT NULL\n");
            return 0;
        }
        printf("RESULT");
        for (size_t k = 0; k < W[w].size; k++) {
            printf(" %02x", (unsigned char)r[k]);
            if (r[k] == '\0')
                break;
        }
        printf("\n");
        return 0;
    }
    fprintf(stderr, "usage: %s W0|W1|W2|W3\n", argv[0]);
    return 2;
}
