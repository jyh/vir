#include <stdint.h>
int32_t sum_copy(const uint8_t *src, int32_t n) {
  uint8_t buf[16];
  if (n > 16) n = 16;
  int32_t s = 0;
  for (int32_t i = 0; i <= n; i++) { buf[i] = src[i]; s += buf[i]; }
  return s;
}
