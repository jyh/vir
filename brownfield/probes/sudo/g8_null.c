#include <stddef.h>
#include <stdint.h>
uint8_t *g8_null(uint8_t *p, int32_t n) { uint8_t *q = p; if (n > 5) return NULL; while (n > 0) { q++; n--; } return q; }
