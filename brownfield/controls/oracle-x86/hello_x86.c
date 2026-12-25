#include <stdio.h>
#include <stdint.h>

/* A probe for row 775: is this binary x86-64, and does it run here? It prints its own architecture macro and one arithmetic fact. */
int main(void) {
#if defined(__x86_64__)
  const char *arch = "x86_64";
#elif defined(__aarch64__)
  const char *arch = "aarch64";
#else
  const char *arch = "other";
#endif
  uint32_t x = 0xFFFFFFFFu;
  printf("arch=%s wrap=%u\n", arch, (unsigned)(x + 2u));
  return 0;
}
