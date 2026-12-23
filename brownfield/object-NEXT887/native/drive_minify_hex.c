/* STATUS-vir row 888: drive one extracted cJSON_Minify on ONE case given as hex in argv[1] ("-" is the empty string), copied
   into a heap region of EXACTLY strlen + 1 bytes (row 887's drive_minify.c form). Prints "OK " and the hex of ALL n bytes of the
   region after the call (cells past the written terminator keep the input's bytes, and T's heap is compared cell for cell).
   RET is the function's return type: void for the object of record (v1.7.10), int for the stand-in S2. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#ifndef RET
#define RET void
#endif
RET cJSON_Minify(char *json);

static int hv(char c)
{
    return c >= '0' && c <= '9' ? c - '0' : c >= 'a' && c <= 'f' ? c - 'a' + 10 : -1;
}

int main(int argc, char **argv)
{
    if (argc != 2) {
        fprintf(stderr, "usage: %s HEX|-\n", argv[0]);
        return 2;
    }
    const char *h = strcmp(argv[1], "-") == 0 ? "" : argv[1];
    size_t L = strlen(h) / 2, n = L + 1, i;
    char *b = malloc(n);
    for (i = 0; i < L; i++) {
        int hi = hv(h[2 * i]), lo = hv(h[2 * i + 1]);
        if (hi < 0 || lo < 0 || (hi == 0 && lo == 0)) {
            fprintf(stderr, "bad hex (or a NUL byte) at %zu\n", i);
            return 2;
        }
        b[i] = (char)(hi * 16 + lo);
    }
    b[L] = 0;
    cJSON_Minify(b);
    printf("OK ");
    for (i = 0; i < n; i++)
        printf("%02x", (unsigned char)b[i]);
    printf("\n");
    free(b);
    return 0;
}
