#include <stdbool.h>
#include <stdint.h>
/* O111 row 511 probe: C bools. clang -O0 stores a bool as i8 and reads it back by `trunc i8 to i1`. */
int32_t bool_logic(int32_t x, int32_t y) {
  bool a = x < y; bool b = x == 7;
  bool c = a ^ b; bool d = !b;
  return (int32_t)a + 2 * (int32_t)b + 4 * (int32_t)c + 8 * (int32_t)d;
}
