#include <stdint.h>
int32_t c4_copy(const uint8_t *p, int32_t n) { while (n > 0) { p++; n--; } const uint8_t *q = p; p = q; return *q + *p; }
