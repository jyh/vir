#include <stdint.h>
/* row 504 probe: a signed char read from a byte region. clang -O0 emits `sext i8 to i32`; byte 255 is -1 as int8_t. */
int32_t sx8(const int8_t *src, int32_t n) {
  int32_t s = src[0];
  return s + n;
}
