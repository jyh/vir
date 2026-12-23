#include <stdint.h>
int64_t c5_mid(const uint8_t *p, int32_t k, int32_t n) { p += k; const uint8_t *q = p; while (n > 0 && *p) { p++; n--; } return p - q; }
