#include <stdint.h>
/* Q-2 (f) probe 3 (a plant): sum_copy with the signed/unsigned length confusion. The clamp is signed; the length is widened as
   UNSIGNED (zext i32 -> i64); the defensive `len < 0` test is always false on the machine. For n < 0 the machine copies about
   2^32 bytes into buf[16]. */
int32_t copy_len(const uint8_t *src, int32_t n) {
  uint8_t buf[16];
  if (n > 16) n = 16;
  int64_t len = (uint32_t)n;
  if (len < 0) return -1;
  int32_t s = 0;
  for (int64_t i = 0; i < len; i++) { buf[i] = src[i]; s += buf[i]; }
  return s;
}
