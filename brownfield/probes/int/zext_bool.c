#include <stdint.h>
/* row 498 probe: a comparison's result used as an int (C gives 0 or 1). clang -O0 emits `zext i1 %cmp to i32`. */
int32_t zext_bool(int32_t x, int32_t y) { int32_t b = (x < y); return b + 1; }
