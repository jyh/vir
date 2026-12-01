#include <stdint.h>
/* O111 item 2 probe (TL1): a 64-bit bitwise and. clang -O0 emits `and i64`. */
int64_t and64(int64_t a, int64_t b) { return a & b; }
