/* start_sudo.c: what each program meets when run_sudo.c calls it (PREDICTIONS-S4-SUDO-START.md). Build for x86-64 with -DRUN_C='"run_sudo.c"'.
     usage: as run_sudo.c's, with the probe of start_sudo.py in the place of the program's image. In the environment: S4_START, the file for the
     states; S4_ARGS and S4_USER, the addresses of the two regions as SudoStart.lean prints them; S4_STRIDE, the bytes from one cell to the next there.
   RUN_C is compiled unchanged but for one macro: when the parent has waited for the child, the state is written out. The probe, called at BASE,
   stores the registers it finds at OUT + 64 and returns; it changes no other memory. Its five words are set to 0 after each read, so a run in which
   the probe did not run reads 0. One line per input:
     size k n TAB rip r14 rbx r12 rsp TAB [CB+16] [CB+24] [ENV0] [ENV0+8] [ENV0+16] [ENV0+24] [RSP0] TAB n cells from S4_ARGS TAB size cells from S4_USER,
   all signed but the first three fields. */
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/types.h>
#include <sys/wait.h>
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
  const uint64_t args = envN("S4_ARGS"), user = envN("S4_USER"), d = envN("S4_STRIDE"), p = OUT + 64;
#define U(a) (unsigned long long)W(a)
  fprintf(f, "%llu %llu %llu\t", (unsigned long long)h[0], (unsigned long long)h[1], (unsigned long long)h[2]);
  fprintf(f, "%llu %llu %llu %llu %llu\t", U(p + 32), U(p), U(p + 8), U(p + 16), U(p + 24));
  fprintf(f, "%llu %llu %llu %llu %llu %llu %llu\t", U(CB + 16), U(CB + 24), U(ENV0), U(ENV0 + 8), U(ENV0 + 16), U(ENV0 + 24), U(RSP0));
  for (uint64_t i = 0; i < h[2]; i++) fprintf(f, "%s%lld", i ? " " : "", (long long)W(args + d * i));
  fprintf(f, "\t");
  for (uint64_t i = 0; i < h[0]; i++) fprintf(f, "%s%lld", i ? " " : "", (long long)W(user + d * i));
  fprintf(f, "\n");
  fflush(f);
  for (int j = 0; j < 5; j++) W(p + 8 * j) = 0;
  return r;
}
