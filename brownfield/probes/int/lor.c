#include <stdint.h>
/* row 516 (PREDICTIONS-T-PHI): C short-circuit OR; clang -O0 merges the two edges with `phi i1 [ true, %entry ], [ %cmp1, %lor.rhs ]`. */
int32_t lor(int32_t a, int32_t b) { return (a > 0) || (b > 0); }
