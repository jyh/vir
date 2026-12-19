/* run_router.c: call the assembled router (S4) once on each test world. Build for x86-64; on an Apple-silicon Mac it runs under
   Rosetta 2.
   usage: run_router P.bin WORLDS.tsv ENVROOM STKROOM        WORLDS line: name TAB class TAB 87 cells, blank-separated
     ENVROOM = env0 - envLo and STKROOM = rsp0 - stkLo, in bytes (multiples of 8): the declared room.
   prints: name verdict r13 buf0 buf1 rsp env stack buf code outside changed
     verdict  DONE | FAULT | OVF | RES (the STATUS word) | STATUS<other> | DIED<signal>
     rsp      ok if rsp = rsp0 + 8 at the return; env, stack: bytes used, from the top; buf: words of BUF written
     code     the CODE cell after the call; changed: every cell that differs from the input, as cell:value, or -
     outside  ok, or the first address that changed outside the region, ENV and STACK (both from their declared low bound), BUF's
              first 64 words and the control block
   The state at the call is S3.DriverCall's, field by field (s3/S3/Place3.lean): rip = base, r14 = BUF, rbx = CB, r12 = env0,
   rsp = rsp0, [rsp0] = the return address, [CB + 16] = envLo, [CB + 24] = stkLo, the two capability words (REGION, 87) at env0, and
   cell i of the region at REGION + 8 i. DriverCall says nothing of the other registers: r13, rcx and rdx are set to the fill pattern,
   so that no row depends on what the C compiler left in them. Each call runs in a child on shared memory, so a bad program cannot
   take the runner down. */
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/wait.h>
#include <unistd.h>

#define BASE 0x200000000000ull
#define ENVLO 0x200100000000ull
#define ROOM 0x10000ull             /* ENV and STACK: 64 KiB mapped each */
#define ENV0 (ENVLO + ROOM - 16)    /* the two capability words end at envTop */
#define STKLO 0x200110000000ull
#define RSP0 (STKLO + ROOM - 8)
#define BUF  0x200120000000ull
#define CB   0x200130000000ull
#define OUT  0x200140000000ull      /* what the call left: [0] returned, [1] r13, [2] rsp, [3] our own rsp */
#define REGION 0x200200000000ull
#define PAGE 0x4000ull
#define CELLS 87
#define PAT 0xa5a5a5a5a5a5a5a5ull
#define W(a) (*(volatile uint64_t *)(a))
#define S_(x) #x
#define S(x) S_(x)
/* The start state, one name per field, so that a test can build the runner with one field wrong (reds_loader.py: -DAT_ENVLO=0). */
#ifndef AT_R14
#define AT_R14 BUF
#endif
#ifndef AT_RBX
#define AT_RBX CB
#endif
#ifndef AT_R12
#define AT_R12 ENV0
#endif
#ifndef AT_RSP
#define AT_RSP (RSP0 + 8)           /* before the call pushes the return address */
#endif
#ifndef AT_ENVLO
#define AT_ENVLO (ENV0 - envroom)
#endif
#ifndef AT_STKLO
#define AT_STKLO (RSP0 - stkroom)
#endif
#ifndef AT_CAPBASE
#define AT_CAPBASE REGION
#endif
#ifndef AT_CAPLEN
#define AT_CAPLEN CELLS
#endif

static const struct { uint64_t a, n; } MAP[] = {{ENVLO, ROOM}, {STKLO, ROOM}, {BUF, PAGE}, {CB, PAGE}, {OUT, PAGE}, {REGION, PAGE}};
#define NMAP (sizeof MAP / sizeof MAP[0])

static void at(uint64_t a, size_t n) {
  /* never MAP_FIXED: it replaces what is there */
  void *p = mmap((void *)a, n, PROT_READ | PROT_WRITE, MAP_SHARED | MAP_ANON, -1, 0);
  if (p != (void *)a) { fprintf(stderr, "address %llx is taken\n", (unsigned long long)a); exit(9); }
}

static void call_router(void) {
  __asm__ volatile(
      "movabsq $" S(0x200140000000) ", %%rax\n\t movq %%rsp, 24(%%rax)\n\t"
      "movq %0, %%r14\n\t movq %1, %%rbx\n\t movq %2, %%r12\n\t movq %4, %%rax\n\t movq %3, %%rsp\n\t"
      "movabsq $0xa5a5a5a5a5a5a5a5, %%r13\n\t movq %%r13, %%rcx\n\t movq %%r13, %%rdx\n\t"
      "callq *%%rax\n\t"                                   /* pushes the return address at rsp0 */
      "movabsq $" S(0x200140000000) ", %%rax\n\t movq %%r13, 8(%%rax)\n\t movq %%rsp, 16(%%rax)\n\t movq 24(%%rax), %%rsp\n\t"
      "movq $1, (%%rax)\n\t"
      :: "r"(AT_R14), "r"(AT_RBX), "r"(AT_R12), "r"(AT_RSP), "r"(BASE)
      : "rax", "rcx", "rdx", "rbx", "r12", "r13", "r14", "cc", "memory");   /* no input sits in a clobbered register */
}

static uint64_t used(uint64_t lo, uint64_t top) {   /* bytes from the lowest word that is not the pattern up to top */
  for (uint64_t a = lo; a < top; a += 8) if (W(a) != PAT) return top - a;
  return 0;
}

int main(int argc, char **argv) {
  if (argc != 5) return 2;
  uint64_t envroom = strtoull(argv[3], 0, 10), stkroom = strtoull(argv[4], 0, 10);
  if (envroom % 8 || stkroom % 8 || envroom > ROOM - 16 || stkroom > ROOM - 8) return 2;
  FILE *f = fopen(argv[1], "rb"); if (!f) return 9;
  at(BASE, 0x100000);
  size_t np = fread((void *)BASE, 1, 0x100000, f); fclose(f);
  if (np == 0 || mprotect((void *)BASE, 0x100000, PROT_READ | PROT_EXEC)) { perror("code"); return 9; }
  for (size_t i = 0; i < NMAP; i++) at(MAP[i].a, MAP[i].n);
  if (!(f = fopen(argv[2], "r"))) return 9;
  static char line[1 << 14];
  while (fgets(line, sizeof line, f)) {
    char *name = strtok(line, "\t"), *cls = strtok(0, "\t"), *q = strtok(0, "\t\n");
    int64_t in[CELLS];
    if (!cls || !q) return 9;
    for (int i = 0; i < CELLS; i++) { char *e; in[i] = strtoll(q, &e, 10); if (e == q) return 9; q = e; }
    for (size_t i = 0; i < NMAP; i++) for (uint64_t a = MAP[i].a; a < MAP[i].a + MAP[i].n; a += 8) W(a) = PAT;
    for (int i = 0; i < CELLS; i++) W(REGION + 8 * i) = (uint64_t)in[i];
    W(CB + 16) = AT_ENVLO; W(CB + 24) = AT_STKLO;
    W(ENV0) = AT_CAPBASE; W(ENV0 + 8) = AT_CAPLEN;
    W(OUT) = 0;
    fflush(stdout);
    pid_t pid = fork();
    if (pid == 0) { alarm(5); call_router(); _exit(0); }
    int st; char v[32];
    if (pid < 0 || waitpid(pid, &st, 0) != pid) return 9;
    uint64_t s = W(CB);
    if (WIFSIGNALED(st)) snprintf(v, sizeof v, "DIED%d", WTERMSIG(st));
    else if (W(OUT) != 1) strcpy(v, "NORETURN");
    else if (s < 4) strcpy(v, (const char *[]){"DONE", "FAULT", "OVF", "RES"}[s]);
    else snprintf(v, sizeof v, "STATUS%llu", (unsigned long long)s);
    uint64_t buf = 0, bad = 0;
    for (uint64_t i = 0; i < 64; i++) if (W(BUF + 8 * i) != PAT) buf = i + 1;
#define CHECK(lo, hi) for (uint64_t a = (lo); a < (hi); a += 8) if (!bad && W(a) != PAT) bad = a;
    CHECK(ENVLO, ENV0 - envroom) CHECK(STKLO, RSP0 - stkroom) CHECK(BUF + 512, BUF + PAGE) CHECK(CB + 32, CB + PAGE)
    CHECK(REGION + 8 * CELLS, REGION + PAGE)
    if (W(CB + 16) != AT_ENVLO) bad = CB + 16;        /* the call leaves these words as they were */
    if (W(CB + 24) != AT_STKLO) bad = CB + 24;
    if (W(ENV0) != AT_CAPBASE || W(ENV0 + 8) != AT_CAPLEN) bad = ENV0;
    printf("%s\t%s\t%llu\t%lld\t%lld\t%s\t%llu\t%llu\t%llu\t%lld\t", name, v, (unsigned long long)W(OUT + 8), (long long)W(BUF),
           (long long)W(BUF + 8), W(OUT + 16) == RSP0 + 8 ? "ok" : "BAD", (unsigned long long)used(ENVLO, ENVLO + ROOM),
           (unsigned long long)used(STKLO, STKLO + ROOM), (unsigned long long)buf, (long long)W(REGION + 8));
    if (bad) printf("%llx\t", (unsigned long long)bad); else printf("ok\t");
    int any = 0;
    for (int i = 0; i < CELLS; i++) if ((int64_t)W(REGION + 8 * i) != in[i]) printf("%s%d:%lld", any++ ? "," : "", i, (long long)W(REGION + 8 * i));
    printf("%s\n", any ? "" : "-");
  }
  return 0;
}
