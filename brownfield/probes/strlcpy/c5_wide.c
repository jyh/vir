#include <stdint.h>
int64_t c5_wide(const int32_t *p, int32_t n) { const int32_t *q = p; while (n > 0) { p++; n--; } return p - q; }
