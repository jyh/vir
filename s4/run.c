/* run.c: run the assembled DEFLATE program (S4) on one or more streams. Build for x86-64; on an Apple-silicon Mac it runs under Rosetta 2.
   usage: run P.bin H.bin MARK OUTDIR JOBS.tsv (MARK is printed nowhere; it names the run)      JOBS line: name TAB path TAB lit(0|1) TAB OUTMAX
   prints: name lit verdict m reason env_used_bytes stack_used_bytes
     verdict: DONE | REJECT | EXIT<status> (left the loop at X) | DIED<signal> | TIMEOUT
   The memory image is AtHead's and initStore's, field by field (s3/S3/Driver3.lean; deflate/VIRDeflate/Statements.lean):
     cell i of the region is the 8-byte word at REGION + 8 i; r14 = BUF, rbx = CB, r12 = env0, rsp = rsp0 + 8, rip = H;
     [CB + 16] = envLo, [CB + 24] = stkLo; the two words at env0 are the capability: REGION, L0 n OUTMAX.
   The proved loop never returns (DONE and REJECT are fixed points of the step), so it runs in a child on shared memory. The parent
   waits for the mode cell, or for the flag the code at X sets, and stops the child. */
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

#define BASE 0x200000000000ull
#define HH   0x200001000000ull
#define XX   0x200001001000ull
#define ENVLO 0x200100000000ull
#define ROOM 0x10000ull             /* ENV and STACK: 64 KiB each */
#define ENV0 (ENVLO + ROOM - 16)    /* the two capability words end at envTop */
#define STKLO 0x200110000000ull
#define RSP0 (STKLO + ROOM - 8)     /* [rsp0] holds the loop's return address */
#define BUF  0x200120000000ull
#define CB   0x200130000000ull
#define FLAG 0x200140000000ull
#define REGION 0x200200000000ull
#define PAT 0xa5a5a5a5a5a5a5a5ull

static const int LBASE[29] = {3,4,5,6,7,8,9,10,11,13,15,17,19,23,27,31,35,43,51,59,67,83,99,115,131,163,195,227,258};
static const int LEXTRA[29] = {0,0,0,0,0,0,0,0,1,1,1,1,2,2,2,2,3,3,3,3,4,4,4,4,5,5,5,5,0};
static const int DBASE[30] = {1,2,3,4,5,7,9,13,17,25,33,49,65,97,129,193,257,385,513,769,1025,1537,2049,3073,4097,6145,8193,12289,16385,24577};
static const int DEXTRA[30] = {0,0,0,0,1,1,2,2,3,3,4,4,5,5,6,6,7,7,8,8,9,9,10,10,11,11,12,12,13,13};
static const int ORDER[19] = {16,17,18,0,8,7,9,6,10,5,11,4,12,3,13,2,14,1,15};

static void *at(uint64_t a, size_t n) {
  /* never MAP_FIXED: it replaces what is there (a first layout near 8 GiB hit the Rosetta runtime's own maps) */
  void *p = mmap((void *)a, n, PROT_READ | PROT_WRITE, MAP_SHARED | MAP_ANON, -1, 0);
  if (p != (void *)a) { fprintf(stderr, "address %llx is taken\n", (unsigned long long)a); exit(9); }
  return p;
}
static size_t slurp(const char *p, unsigned char **b) {
  FILE *f = fopen(p, "rb"); if (!f) { perror(p); exit(9); }
  fseek(f, 0, SEEK_END); long n = ftell(f); fseek(f, 0, SEEK_SET);
  *b = malloc(n + 1); if (fread(*b, 1, n, f) != (size_t)n) exit(9); fclose(f); return n;
}
static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec + t.tv_nsec * 1e-9; }
static uint64_t used(uint64_t lo, uint64_t top) {   /* bytes from the lowest word that is not the pattern up to top */
  for (uint64_t a = lo; a < top; a += 8) if (*(uint64_t *)a != PAT) return top - a;
  return 0;
}

int main(int argc, char **argv) {
  if (argc != 6) return 2;
  unsigned char *P, *Hb; size_t np = slurp(argv[1], &P), nh = slurp(argv[2], &Hb);
  char *code = at(BASE, 0x2000000);
  memcpy(code, P, np); memcpy((void *)HH, Hb, nh);
  unsigned char x[] = {0x48, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0, 0x48, 0xc7, 0x00, 1, 0, 0, 0, 0xeb, 0xfe}; /* [FLAG] = 1; spin */
  uint64_t fl = FLAG; memcpy(x + 2, &fl, 8); memcpy((void *)XX, x, sizeof x);
  if (mprotect(code, 0x2000000, PROT_READ | PROT_EXEC)) { perror("mprotect"); return 9; }
  FILE *j = fopen(argv[5], "r"); if (!j) return 9;
  char line[4096];
  double limit = getenv("S4_TIMEOUT") ? atof(getenv("S4_TIMEOUT")) : 30;   /* seconds a stream may take */
  while (fgets(line, sizeof line, j)) {
    char *name = strtok(line, "\t"), *path = strtok(0, "\t"), *lit = strtok(0, "\t"), *oms = strtok(0, "\t\n");
    unsigned char *in; uint64_t n = slurp(path, &in), om = strtoull(oms, 0, 10);
    uint64_t L0 = n + om + 3473 + 153, X = 2080 + n + om + 1393;
    at(ENVLO, ROOM); at(STKLO, ROOM + 4096); at(BUF, 4096); at(CB, 4096); at(FLAG, 4096); at(REGION, (L0 * 8 + 0xffff) & ~0xffffull);
    for (uint64_t a = 0; a < ROOM; a += 8) { *(uint64_t *)(ENVLO + a) = PAT; *(uint64_t *)(STKLO + a) = PAT; }
    int64_t *c = (int64_t *)REGION;
    c[15] = n; c[16] = om; c[17] = lit[0] == '1'; c[2079] = X;
    for (uint64_t i = 0; i < n; i++) c[2080 + i] = in[i];
    for (int i = 0; i < 29; i++) { c[X + 16 + i] = LBASE[i]; c[X + 45 + i] = LEXTRA[i]; }
    for (int i = 0; i < 30; i++) { c[X + 74 + i] = DBASE[i]; c[X + 104 + i] = DEXTRA[i]; }
    for (int i = 0; i < 19; i++) c[X + 134 + i] = ORDER[i];
    ((uint64_t *)CB)[2] = ENVLO; ((uint64_t *)CB)[3] = STKLO;
    ((uint64_t *)ENV0)[0] = REGION; ((uint64_t *)ENV0)[1] = L0;
    fflush(stdout);
    pid_t pid = fork();
    if (pid == 0) {
      __asm__ volatile("movq %0, %%r14; movq %1, %%rbx; movq %2, %%r12; movq %3, %%rax; movq %4, %%rsp; jmpq *%%rax"
                       :: "r"((uint64_t)BUF), "r"((uint64_t)CB), "r"((uint64_t)ENV0), "r"((uint64_t)HH), "r"((uint64_t)RSP0 + 8)
                       : "r14", "r12", "rax", "memory");
      _exit(7);
    }
    volatile int64_t *mode = c; volatile uint64_t *flag = (uint64_t *)FLAG;
    double t0 = now(); char v[32]; int st, dead = 0;
    for (;;) {
      if (*mode == 98) { strcpy(v, "DONE"); break; }
      if (*mode == 99) { strcpy(v, "REJECT"); break; }
      if (*flag) { snprintf(v, sizeof v, "EXIT%llu", (unsigned long long)*(uint64_t *)CB); break; }
      if (waitpid(pid, &st, WNOHANG) == pid) { dead = 1; snprintf(v, sizeof v, "DIED%d", WIFSIGNALED(st) ? WTERMSIG(st) : -1); break; }
      if (now() - t0 > limit) { strcpy(v, "TIMEOUT"); break; }
      usleep(20);
    }
    usleep(2000);                                    /* the step that set the mode has finished; the mode is a fixed point */
    if (!dead) { kill(pid, SIGKILL); waitpid(pid, &st, 0); }
    uint64_t m = c[3];
    printf("%s\t%s\t%s\t%llu\t%lld\t%llu\t%llu\n", name, lit, v, (unsigned long long)m, (long long)c[14],
           (unsigned long long)used(ENVLO, ENVLO + ROOM), (unsigned long long)used(STKLO, STKLO + ROOM));
    if (!strcmp(v, "DONE") && m <= om) {
      char o[4096]; snprintf(o, sizeof o, "%s/%s.%s.bin", argv[4], name, lit);
      FILE *f = fopen(o, "wb"); if (!f) return 9;
      for (uint64_t i = 0; i < m; i++) { if (c[2080 + n + i] < 0 || c[2080 + n + i] > 255) { printf("NOTABYTE\n"); return 9; } fputc((int)c[2080 + n + i], f); }
      fclose(f);
    }
    munmap((void *)REGION, (L0 * 8 + 0xffff) & ~0xffffull); munmap((void *)ENVLO, ROOM); munmap((void *)STKLO, ROOM + 4096);
    munmap((void *)BUF, 4096); munmap((void *)CB, 4096); munmap((void *)FLAG, 4096); free(in);
  }
  return 0;
}
