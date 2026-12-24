/* native_cares.c: the C function itself, compiled by clang, on the names of cares_test.py. Link with object-CARES/cares_encode.c.
   usage: native_cares JOBS.bin, as run_cares.c reads them; the room is not used: the buffer is long enough for every name
   prints: answer TAB the changed bytes as place:value, or -      The buffer is filled with 0xaa, which the writer never writes on these names. */
#include <stdint.h>
#include <stdio.h>
#include <string.h>
int cares_encode(unsigned char *q0, const char *name);
#define M 512
int main(int argc, char **argv) {
  if (argc != 2) return 2;
  FILE *f = fopen(argv[1], "rb"); if (!f) return 9;
  uint64_t h[2]; static unsigned char A[2 * M], U[2 * M];
  while (fread(h, 8, 2, f) == 2) {
    uint64_t n = h[1];
    if (n > M) return 9;
    memset(A, 0xa5, sizeof A); if (fread(A, 1, n, f) != n) return 9;
    memset(U, 0xaa, sizeof U);
    printf("%d\t", cares_encode(U, (char *)A));
    int any = 0;
    for (int i = 0; i < 2 * M; i++) if (U[i] != 0xaa) printf("%s%d:%d", any++ ? "," : "", i, U[i]);
    printf("%s\n", any ? "" : "-");
  }
  return 0;
}
