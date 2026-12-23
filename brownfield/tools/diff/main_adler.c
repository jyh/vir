/* row 531 (PREDICTIONS-T-ADLER TA4): the native side of the adler32_z differential. stdin: lines "adler len b0 ... b(len-1)";
   stdout: adler32_z's result per line, as an unsigned decimal. Linked with object-ADLER/adler32_z.c, clang -O0. */
#include <stdio.h>
#include <stdlib.h>
#include <stddef.h>
unsigned long adler32_z(unsigned long adler, const unsigned char *buf, size_t len);
int main(void) {
  unsigned long adler; size_t len;
  while (scanf("%lu %zu", &adler, &len) == 2) {
    unsigned char *buf = malloc(len ? len : 1);
    if (!buf) return 2;
    for (size_t j = 0; j < len; j++) { unsigned b; if (scanf("%u", &b) != 1) return 2; buf[j] = (unsigned char)b; }
    printf("%lu\n", adler32_z(adler, buf, len));
    free(buf);
  }
  return 0;
}
