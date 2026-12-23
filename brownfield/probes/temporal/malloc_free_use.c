#include <stdint.h>
#include <stdlib.h>
int32_t malloc_free_use(int32_t n) { uint8_t *p = malloc(16); p[0] = (uint8_t)n; free(p); return p[0]; }
