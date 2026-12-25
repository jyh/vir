#include <stdint.h>
int64_t g6a_wide(uint8_t *p, int32_t n) { uint8_t *q = p; if (q - p > n) return -1; *(int32_t *)q = 5; return 0; }
