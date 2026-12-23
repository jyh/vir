#include <stdint.h>
int32_t xm_fwd(const uint8_t *p) { p += 3; const uint8_t *q = p + 2; p = q + 1; return *q + *p; }
