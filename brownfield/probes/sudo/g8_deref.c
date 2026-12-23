#include <stddef.h>
#include <stdint.h>
int32_t g8_deref(uint8_t *p, int32_t n) { uint8_t *q = p; if (n > 5) q = NULL; return *q; }
