/* start_image.c: what the DEFLATE program meets when run.c starts it (PREDICTIONS-S4-DEFLATE-AT.md, DA5). Build for x86-64:
     cc -arch x86_64 -O1 -Wall -DRUN_C='"run.c"' start_image.c -o image
     usage: image P.bin PROBE.bin OUT.tsv WORKDIR JOBS.tsv     (PROBE.bin takes the place of the driver loop's image H.bin)
   RUN_C is compiled unchanged but for one macro: where the parent stops the child, the memory is written to OUT.tsv first. PROBE.bin, made by
   start_image.py, stores the registers it finds at H after the flag cell and leaves at X; it touches no other memory. So the memory is
   what run.c built, and the registers are what its assembler line set.
     J name reading n OUTMAX L0 · R rip r14 rbx r12 rsp · W [CB+16] [CB+24] [ENV0] [ENV0+8] · then index TAB value for each cell
     of the region that is not 0, as signed decimals */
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

static void image(const char *path, const char *name, const char *lit, uint64_t n, uint64_t om, uint64_t L0, const int64_t *c,
                  const uint64_t *flag, const uint64_t *cb, const uint64_t *env) {
  static int first = 1;
  FILE *f = fopen(path, first ? "w" : "a");
  if (!f) { perror(path); exit(9); }
  first = 0;
  fprintf(f, "J\t%s\t%s\t%llu\t%llu\t%llu\n", name, lit, (unsigned long long)n, (unsigned long long)om, (unsigned long long)L0);
  fprintf(f, "R\t%llu\t%llu\t%llu\t%llu\t%llu\n", (unsigned long long)flag[1], (unsigned long long)flag[2], (unsigned long long)flag[3],
          (unsigned long long)flag[4], (unsigned long long)flag[5]);
  fprintf(f, "W\t%llu\t%llu\t%llu\t%llu\n", (unsigned long long)cb[2], (unsigned long long)cb[3], (unsigned long long)env[0],
          (unsigned long long)env[1]);
  for (uint64_t i = 0; i < L0; i++) if (c[i]) fprintf(f, "%llu\t%lld\n", (unsigned long long)i, (long long)c[i]);
  fclose(f);
}

#define kill(p, s) (image(argv[3], name, lit, n, om, L0, c, (uint64_t *)FLAG, (uint64_t *)CB, (uint64_t *)ENV0), kill(p, s))
#include RUN_C
