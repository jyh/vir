#include <stdint.h>
#include <stdlib.h>
int32_t free_realloc(int32_t n) { uint8_t *p = malloc(4); free(p); uint8_t *q = malloc(4); q[0] = (uint8_t)n; return p[0]; }
