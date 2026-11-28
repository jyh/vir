#include <stdint.h>
void store_local_addr(uint8_t **out) { uint8_t b[4]; b[0] = 1; *out = b; }
