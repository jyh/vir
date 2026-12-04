#include <stdint.h>
int32_t xm_edge(const uint8_t *p) { const uint8_t *q = p + 16; q -= 1; return *q; }
