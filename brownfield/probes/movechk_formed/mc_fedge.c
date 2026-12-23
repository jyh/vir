#include <stdint.h>
int32_t mc_fedge(const uint8_t *p) { return *(p + 16 - 1); }
