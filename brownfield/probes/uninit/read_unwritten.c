#include <stdint.h>
int32_t read_unwritten(int32_t n) { uint8_t buf[16]; buf[0] = 1; return buf[1]; }
