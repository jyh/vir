#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
int32_t sum_copy(const uint8_t *src, int32_t n);
int main(int argc, char **argv) {
  /* stdin: lines "n b0 ... b15"; stdout: one result per line */
  int n; uint8_t src[16];
  while (scanf("%d", &n) == 1) {
    for (int j = 0; j < 16; j++) { int b; if (scanf("%d", &b) != 1) return 2; src[j] = (uint8_t)b; }
    printf("%d\n", sum_copy(src, n));
  }
  return 0;
}
