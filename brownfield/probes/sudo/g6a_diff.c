#include <stdint.h>
int64_t g6a_diff(uint8_t *p, int32_t n) { uint8_t *q = p; while (n > 0) { if (q - p > 4) return -1; *q++ = 7; n--; } return q - p; }
