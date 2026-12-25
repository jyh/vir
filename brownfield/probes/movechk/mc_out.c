#include <stdint.h>
int32_t mc_out(const uint8_t *p) { p += 20; p -= 19; return *p; }
