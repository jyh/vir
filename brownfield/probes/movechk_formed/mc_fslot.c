#include <stdint.h>
int32_t mc_fslot(const uint8_t *p) { const uint8_t *q = p + 20; return *(q - 19); }
