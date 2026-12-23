#include <stdint.h>
int32_t xm_out(const uint8_t *p) { const uint8_t *q = p + 20; q -= 19; return *q; }
