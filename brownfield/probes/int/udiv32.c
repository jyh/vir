#include <stdint.h>
/* O111 item 2 probe (TL1): an unsigned division; C is UB only when b == 0. clang -O0 emits `udiv i32`. */
uint32_t udiv32(uint32_t a, uint32_t b) { return a / b; }
