#include <stdint.h>
/* Q-2 (f) probe 1: unsigned arithmetic, where C means wrap. clang -O0 emits a flagless `add i32`. */
uint32_t u32_add(uint32_t a) { return a + 1u; }
