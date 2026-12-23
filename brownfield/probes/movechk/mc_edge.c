#include <stdint.h>
int32_t mc_edge(const uint8_t *p) { p += 16; p -= 1; return *p; }
