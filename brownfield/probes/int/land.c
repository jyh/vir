#include <stdint.h>
/* row 516 (PREDICTIONS-T-PHI): C short-circuit AND; clang -O0 merges the two edges with `phi i1 [ false, %entry ], [ %cmp1, %land.rhs ]`. */
int32_t land(int32_t a, int32_t b) { return (a > 0) && (b > 0); }
