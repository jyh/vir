#include <stdint.h>
int32_t xm_two(const uint8_t *p, const uint8_t *r) { const uint8_t *q = p; q = r + 1; return *q; }
