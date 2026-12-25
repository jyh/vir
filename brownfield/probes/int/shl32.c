#include <stdint.h>
/* O111 item 2 probe (TL1): an unsigned shift; C is UB only when k >= 32. clang -O0 emits `shl i32`. */
uint32_t shl32(uint32_t a, uint32_t k) { return a << k; }
