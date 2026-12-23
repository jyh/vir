/* STATUS-vir row 780 (PREDICTIONS-ORACLE-SUMCOPY): the native harness for object/sum_copy.c (its own translation unit).
 * stdin: lines "n L b0 ... b(L-1)". src is a heap block of EXACTLY L bytes (L = 0: no block at all, src = NULL, which sum_copy
 * must not read: it reads src[i] only for i < min(n, 16)). stdout: sum_copy's int32 result per line, as a signed decimal. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

int32_t sum_copy(const uint8_t *src, int32_t n);

int main(void) {
    long n;
    size_t len;
    while (scanf("%ld %zu", &n, &len) == 2) {
        uint8_t *src = len ? malloc(len) : NULL;
        if (len && src == NULL) {
            fprintf(stderr, "malloc(%zu) returned NULL\n", len);
            return 3;
        }
        for (size_t j = 0; j < len; j++) {
            unsigned b;
            if (scanf("%u", &b) != 1) {
                fprintf(stderr, "bad byte\n");
                return 2;
            }
            src[j] = (uint8_t)b;
        }
        printf("%d\n", (int)sum_copy(src, (int32_t)n));
        free(src);
    }
    return 0;
}
