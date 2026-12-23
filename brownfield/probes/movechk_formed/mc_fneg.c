#include <stdint.h>
int32_t mc_fneg(const uint8_t *p) { return *(p - 1 + 1); }
