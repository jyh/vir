/* run_cares.c: call the compiled name writer of PREDICTIONS-S4-CARES.md once for each case. run_sudo.c with one program and no field to patch; the addresses are its own.
   usage: run_cares P.bin JOBS.bin
     JOBS    for each call, little-endian: room, n (8 bytes each), then n bytes: the name with its NUL
   prints, for each call: verdict r13 answer0 answer1 env_used stack_used, then every cell that changed, as place:value, or -
     a place is a<i> for cell i of the name, u<i> for cell i of the buffer; i is negative before it, and at or above its size behind it
   EVERY cell that is not the name's holds a pattern, the buffer's own too: so a written 0 shows, and a read behind the name does not find a NUL.
   One child runs case after case, and a new one starts behind a case that killed it: with a child for each case Rosetta translates the code each time, and the 81,534 calls of the test took over five minutes.
   At env0 stand the name's address and n, then the buffer's address and its room, as DriverCall has them in `cares_p1_x86_value_tight`. */
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/wait.h>
#include <unistd.h>

#define BASE  0x200000000000ull
#define ENVLO 0x200100000000ull
#define ROOM  0x100000ull           /* ENV and STACK: 1 MiB each */
#define ENV0  (ENVLO + ROOM - 32)   /* the four capability words end at envTop */
#define STKLO 0x200110000000ull
#define RSP0  (STKLO + ROOM - 8)
#define BUF   0x200120000000ull
#define CB    0x200130000000ull
#define OUT   0x200140000000ull     /* [0] returned, [1] r13, [2] rsp, [3] our own rsp, [4] our own rbp, [5] the case */
#define ARGS  (0x200200000000ull + 8 * MARK)
#define USER  (0x200300000000ull + 8 * MARK)
#define PAGE  0x4000ull
#define MARK  512                    /* cells */
#define PAT   0xa5a5a5a5a5a5a5a5ull
#define W(a) (*(volatile uint64_t *)(a))

static void *at(uint64_t a, size_t n) {
  void *p = mmap((void *)a, n, PROT_READ | PROT_WRITE, MAP_SHARED | MAP_ANON, -1, 0);   /* never MAP_FIXED: it replaces what is there */
  if (p != (void *)a) { fprintf(stderr, "address %llx is taken\n", (unsigned long long)a); exit(9); }
  return p;
}
static uint64_t used(uint64_t lo, uint64_t top) { for (uint64_t a = lo; a < top; a += 8) if (W(a) != PAT) return top - a; return 0; }

static void call(void) {
  __asm__ volatile(
      "movabsq $0x200140000000, %%rax\n\t movq %%rsp, 24(%%rax)\n\t movq %%rbp, 32(%%rax)\n\t"
      "movabsq %0, %%r14\n\t movabsq %1, %%rbx\n\t movabsq %2, %%r12\n\t movabsq %3, %%rax\n\t movq %%rax, %%rsp\n\t movabsq %4, %%rax\n\t"
      "movabsq $0xa5a5a5a5a5a5a5a5, %%r13\n\t movq %%r13, %%rcx\n\t movq %%r13, %%rdx\n\t"
      "callq *%%rax\n\t"
      "movabsq $0x200140000000, %%rax\n\t movq %%r13, 8(%%rax)\n\t movq %%rsp, 16(%%rax)\n\t movq 24(%%rax), %%rsp\n\t movq 32(%%rax), %%rbp\n\t movq $1, (%%rax)\n\t"
      :: "i"(BUF), "i"(CB), "i"(ENV0), "i"(RSP0 + 8), "i"(BASE)
      : "rax", "rcx", "rdx", "rbx", "rsi", "rdi", "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15", "cc", "memory");
}

#define ALL ((int)(PAGE / 8))
#define MAXCASES 100000
static unsigned char *job[MAXCASES];
static uint64_t a0[PAGE / 8], u0[PAGE / 8];

/* What the two pages hold before case k. */
static void before(int k, uint64_t *room, uint64_t *n) {
  memcpy(room, job[k], 8); memcpy(n, job[k] + 8, 8);
  for (int i = 0; i < ALL; i++) { int j = i - MARK; a0[i] = j >= 0 && j < (int)*n ? job[k][16 + j] : PAT; u0[i] = PAT; }
}

static void prepare(int k) {
  uint64_t room, n; before(k, &room, &n);
  for (uint64_t a = 0; a < ROOM; a += 8) { W(ENVLO + a) = PAT; W(STKLO + a) = PAT; }
  for (uint64_t a = 0; a < PAGE; a += 8) { W(BUF + a) = PAT; W(CB + a) = PAT; }
  for (int i = 0; i < ALL; i++) { W(ARGS - 8 * MARK + 8 * i) = a0[i]; W(USER - 8 * MARK + 8 * i) = u0[i]; }
  W(CB + 16) = ENVLO; W(CB + 24) = STKLO;
  W(ENV0) = ARGS; W(ENV0 + 8) = n; W(ENV0 + 16) = USER; W(ENV0 + 24) = room; W(OUT) = 0; W(OUT + 40) = k;
}

static void report(int k, int sig) {
  uint64_t room, n; before(k, &room, &n);
  uint64_t s = W(CB); char v[32];
  if (sig) snprintf(v, sizeof v, "DIED%d", sig);
  else if (W(OUT) != 1 || W(OUT + 16) != RSP0 + 8) strcpy(v, "NORETURN");
  else if (s < 4) strcpy(v, (const char *[]){"DONE", "FAULT", "OVF", "RES"}[s]);
  else strcpy(v, "STATUS?");
  printf("%s\t%lld\t%lld\t%lld\t%llu\t%llu\t", v, (long long)W(OUT + 8), (long long)W(BUF), (long long)W(BUF + 8), (unsigned long long)used(ENVLO, ENVLO + ROOM),
         (unsigned long long)used(STKLO, STKLO + ROOM));
  int any = 0;
  for (int i = 0; i < ALL; i++) {
    uint64_t x = W(ARGS - 8 * MARK + 8 * i), y = W(USER - 8 * MARK + 8 * i);
    if (x != a0[i]) printf("%sa%d:%lld", any++ ? "," : "", i - MARK, (long long)x);
    if (y != u0[i]) printf("%su%d:%lld", any++ ? "," : "", i - MARK, (long long)y);
  }
  printf("%s\n", any ? "" : "-");
  fflush(stdout);
}

int main(int argc, char **argv) {
  if (argc != 3) return 2;
  static unsigned char img[1 << 20]; FILE *f = fopen(argv[1], "rb"); if (!f) return 9;
  size_t np = fread(img, 1, sizeof img, f); fclose(f);
  if (!(f = fopen(argv[2], "rb"))) return 9;
  int N = 0; uint64_t h[2];
  while (fread(h, 8, 2, f) == 2) {
    if (N == MAXCASES || h[0] > MARK || h[1] > MARK || !(job[N] = malloc(16 + h[1]))) return 9;
    memcpy(job[N], h, 16); if (fread(job[N] + 16, 1, h[1], f) != h[1]) return 9;
    N++;
  }
  fclose(f);
  at(BASE, 1 << 20); at(ENVLO, ROOM); at(STKLO, ROOM); at(BUF, PAGE); at(CB, PAGE); at(OUT, PAGE); at(ARGS - 8 * MARK, PAGE); at(USER - 8 * MARK, PAGE);
  memcpy((void *)BASE, img, np);
  if (mprotect((void *)BASE, 1 << 20, PROT_READ | PROT_EXEC)) return 9;
  for (int k = 0; k < N; ) {
    W(OUT + 40) = k;
    pid_t pid = fork();
    if (pid == 0) { for (; k < N; k++) { prepare(k); alarm(10); call(); alarm(0); report(k, 0); } _exit(0); }
    int st; if (pid < 0 || waitpid(pid, &st, 0) != pid) return 9;
    if (WIFSIGNALED(st)) { k = (int)W(OUT + 40); report(k, WTERMSIG(st)); k++; }
    else if (WEXITSTATUS(st) == 0) k = N;
    else return 9;
  }
  return 0;
}
