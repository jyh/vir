/* native_sudo.c: the C function itself, compiled by clang, on the inputs of sudo_test.py. Link with object-SUDO/unescape_packed.c or unescape_packed_fixed.c.
   usage: native_sudo JOBS.bin, as run_sudo.c reads them      prints: answer (1 the buffer, 0 NULL, 2 something else) TAB the changed bytes as place:value, or -
   The buffer has size bytes that hold 0; 512 bytes before it and 1,536 behind it hold 0xa5; the bytes behind the arguments are 0. */
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
char *unescape_packed(char *user_args, size_t size, char *from, size_t k);
#define M 512
int main(int argc, char **argv) {
  if (argc != 2) return 2;
  FILE *f = fopen(argv[1], "rb"); if (!f) return 9;
  uint64_t h[3]; static unsigned char A[4 * M], U[4 * M], U0[4 * M];
  while (fread(h, 8, 3, f) == 3) {
    uint64_t size = h[0], n = h[2];
    if (n > M || size > M) return 9;
    memset(A, 0, sizeof A); if (fread(A + M, 1, n, f) != n) return 9;
    memset(U, 0xa5, sizeof U); memset(U + M, 0, size); memcpy(U0, U, sizeof U);
    char *r = unescape_packed((char *)U + M, size, (char *)A + M, h[1]);
    printf("%d\t", r == (char *)U + M ? 1 : r ? 2 : 0);
    int any = 0;
    for (int i = 0; i < 4 * M; i++) if (U[i] != U0[i]) printf("%s%d:%d", any++ ? "," : "", i - M, U[i]);
    printf("%s\n", any ? "" : "-");
  }
  return 0;
}
