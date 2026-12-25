/* start_crc.c: what crc32_z's program meets when run_crc.c calls it (PREDICTIONS-S4-CRC-START.md). Build for x86-64 with -DRUN_C='"run_crc.c"'.
     usage: as run_crc.c's, with the probe of start_crc.py in the place of the program's image. In the environment: S4_START, the file for the
     states; S4_TABLE and S4_DATA, the addresses of the table's and the buffer's regions as CrcStart.lean prints them; S4_STRIDE, the bytes from one
     cell to the next there.
   RUN_C is compiled unchanged but for one macro: when the parent has waited for the child, the state is written out. The probe, called at BASE,
   stores the registers it finds at OUT + 64 and returns; it changes no other memory. Its five words are set to 0 after each read, so a run in which
   the probe did not run reads 0. One line per job:
     crc len add TAB rip r14 rbx r12 rsp TAB [CB+16] [CB+24] [ENV0] [ENV0+8] [ENV0+16] [ENV0+24] [RSP0] TAB the buffer's cells from S4_DATA, len of
     them or 1 if len is 0 (run_crc.c's rule) TAB the 256 table cells from S4_TABLE, all signed but the first three fields. */
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/types.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

static pid_t state(pid_t r, const uint64_t *h);
#define waitpid(p, s, o) state(waitpid(p, s, o), h)
#include RUN_C
#undef waitpid

static uint64_t envN(const char *k) {
  const char *v = getenv(k);
  if (!v) { fprintf(stderr, "%s is not set\n", k); exit(9); }
  return strtoull(v, 0, 10);
}

static pid_t state(pid_t r, const uint64_t *h) {
  static FILE *f;
  if (!f && !(f = fopen(getenv("S4_START"), "w"))) { perror("S4_START"); exit(9); }
  const uint64_t tab = envN("S4_TABLE"), data = envN("S4_DATA"), d = envN("S4_STRIDE"), p = OUT + 64, nb = h[1] ? h[1] : 1;
#define U(a) (unsigned long long)W(a)
  fprintf(f, "%llu %llu %llu\t", (unsigned long long)h[0], (unsigned long long)h[1], (unsigned long long)h[2]);
  fprintf(f, "%llu %llu %llu %llu %llu\t", U(p + 32), U(p), U(p + 8), U(p + 16), U(p + 24));
  fprintf(f, "%llu %llu %llu %llu %llu %llu %llu\t", U(CB + 16), U(CB + 24), U(ENV0), U(ENV0 + 8), U(ENV0 + 16), U(ENV0 + 24), U(RSP0));
  for (uint64_t i = 0; i < nb; i++) fprintf(f, "%s%lld", i ? " " : "", (long long)W(data + d * i));
  fprintf(f, "\t");
  for (uint64_t i = 0; i < 256; i++) fprintf(f, "%s%lld", i ? " " : "", (long long)W(tab + d * i));
  fprintf(f, "\n");
  fflush(f);
  for (int j = 0; j < 5; j++) W(p + 8 * j) = 0;
  return r;
}
