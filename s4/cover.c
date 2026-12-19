/* cover.c: run.c, and which way each conditional jump of the compiled DEFLATE program went (PREDICTIONS-S4-DEFLATE-COVER.md). Build for x86-64:
     cc -arch x86_64 -O1 -Wall cover.c -o cover
     usage: COVER_OUT=file COVER_N=bytes [COVER_ER=env room] [COVER_SR=stack room] [COVER_CELL=k, to make cell X + k too large by 1]
            cover P.bin H.bin MARK OUTDIR JOBS.tsv          (P.bin is cover_deflate.py's image, with a stub per jump)
   RUN_C is compiled unchanged but for two macros: before the child starts, a page that the stubs can write is mapped and cleared; where the
   parent stops the child, one line is added to COVER_OUT: name TAB reading TAB two characters per jump, not taken and taken, 0 or 1. */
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
#ifndef RUN_C
#define RUN_C "run.c"
#endif

static unsigned char *map_;
static void clear_(uint64_t a) {
  if (!map_) {
    map_ = mmap((void *)a, 8192, PROT_READ | PROT_WRITE, MAP_SHARED | MAP_ANON, -1, 0);
    if (map_ != (void *)a) { fprintf(stderr, "address %llx is taken\n", (unsigned long long)a); exit(9); }
  }
  memset(map_, 0, 8192);
}
static void dump_(const char *name, const char *lit) {
  static FILE *f;
  if (!f && !(f = fopen(getenv("COVER_OUT"), "w"))) { perror("COVER_OUT"); exit(9); }
  fprintf(f, "%s\t%s\t", name, lit);
  for (int i = 0; i < atoi(getenv("COVER_N")); i++) fputc('0' + map_[i], f);
  fputc('\n', f); fflush(f);
}

static uint64_t room_(const char *v, uint64_t full) { return getenv(v) ? strtoull(getenv(v), 0, 10) : full; }

#define fork() (clear_(BASE + 0x2000000), ((uint64_t *)CB)[2] = ENV0 - room_("COVER_ER", ENV0 - ENVLO), \
                ((uint64_t *)CB)[3] = RSP0 - room_("COVER_SR", RSP0 - STKLO), \
                c[X + room_("COVER_CELL", 0)] += getenv("COVER_CELL") != 0, fork())
#define kill(p, s) (dump_(name, lit), kill(p, s))
#include RUN_C
