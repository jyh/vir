#include <stdint.h>
/* row 501 probe: an unsigned compare of a signed value. clang -O0 emits `icmp ult i32`; x = -1 is 4294967295 unsigned. */
int32_t ucmp(int32_t x, int32_t y) {
  uint32_t u = (uint32_t)x, v = (uint32_t)y;
  return (u < v) + 2 * (u <= v) + 4 * (u > v) + 8 * (u >= v);
}
