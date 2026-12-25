#include <stdint.h>
int32_t mc_neg(const uint8_t *p) { p -= 1; p += 1; return *p; }
