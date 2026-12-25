#include <stdint.h>
/* O111 item 2 probe (TL1): a narrowing cast. clang -O0 emits `trunc i32 to i8`, then `zext i8 to i32`. */
int32_t trunc8(int32_t a) { uint8_t b = (uint8_t)a; return b + 1; }
