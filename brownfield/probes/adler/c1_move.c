#include <stdint.h>
int32_t c1_move(const uint8_t *p, int32_t n) { int32_t s = 0; while (n > 0) { s += *p++; n--; } return s; }
