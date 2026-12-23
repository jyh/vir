#include <stdint.h>
/* Q-2 (f) probe 2: signed arithmetic, where overflow is UB. clang -O0 emits `add nsw i32`. */
int32_t s32_ovf(int32_t a) { return a + 1; }
