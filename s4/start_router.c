/* start_router.c: what the router meets when run_router.c calls it (PREDICTIONS-S4-ROUTER-START.md). Build for x86-64, with
     -DRUN_C='"run_router.c"', and any -DAT_... of run_router.c.    usage: as run_router.c's, with the probe of start_router.py in the place
   of the router's image, and the file for the states in the environment as S4_START.
   RUN_C is compiled unchanged but for one macro: when the parent has waited for the child, the state is written out. The probe, called at BASE,
   stores the registers it finds at OUT + 64 and returns; it changes no other memory. One line per world:
     name TAB rip r14 rbx r12 rsp TAB [CB+16] [CB+24] [ENV0] [ENV0+8] [RSP0] TAB the 87 cells, signed */
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/types.h>
#include <sys/wait.h>
#include <unistd.h>

static pid_t state(pid_t r, const char *name);
#define waitpid(p, s, o) state(waitpid(p, s, o), name)
#include RUN_C
#undef waitpid

static pid_t state(pid_t r, const char *name) {
  static FILE *f;
  if (!f && !(f = fopen(getenv("S4_START"), "w"))) { perror("S4_START"); exit(9); }
#define U(a) (unsigned long long)W(a)
  uint64_t p = OUT + 64;
  fprintf(f, "%s\t%llu %llu %llu %llu %llu\t", name, U(p + 32), U(p), U(p + 8), U(p + 16), U(p + 24));
  fprintf(f, "%llu %llu %llu %llu %llu\t", U(CB + 16), U(CB + 24), U(ENV0), U(ENV0 + 8), U(RSP0));
  for (int i = 0; i < CELLS; i++) fprintf(f, "%lld%c", (long long)W(REGION + 8 * i), i + 1 < CELLS ? ' ' : '\n');
  fflush(f);
  return r;
}
