/* run_sudo.c: call one of the three compiled loops of PREDICTIONS-S4-SUDO.md once for each input. run_crc.c with two other regions.
   usage: run_sudo P.bin SITES.tsv JOBS.bin
     SITES   two lines, size and k: the offset in the image of the 8-byte field that `mov rax, imm` loads, and the value that the image has there
     JOBS    for each call, little-endian: size, k, n (8 bytes each), then n bytes: the packed arguments and what lies behind them
   prints, for each call: verdict r13 answer0 answer1 env_used stack_used, then every cell that changed, as place:value, or -
     a place is a<i> for cell i of the arguments, u<i> for cell i of user_args; i is negative before it, and at or above its size behind it
   user_args has size cells. MARK cells before it and behind it, and the cells before the arguments, hold a pattern; the cells behind the arguments hold 0.
   At env0 stand the arguments' address and n, then user_args' address and size, as DriverCall has them in `unesc_x86`. */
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
#define OUT   0x200140000000ull     /* [0] returned, [1] r13, [2] rsp, [3] our own rsp */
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
      "movabsq $0x200140000000, %%rax\n\t movq %%rsp, 24(%%rax)\n\t"
      "movq %0, %%r14\n\t movq %1, %%rbx\n\t movq %2, %%r12\n\t movq %4, %%rax\n\t movq %3, %%rsp\n\t"
      "movabsq $0xa5a5a5a5a5a5a5a5, %%r13\n\t movq %%r13, %%rcx\n\t movq %%r13, %%rdx\n\t"
      "callq *%%rax\n\t"
      "movabsq $0x200140000000, %%rax\n\t movq %%r13, 8(%%rax)\n\t movq %%rsp, 16(%%rax)\n\t movq 24(%%rax), %%rsp\n\t movq $1, (%%rax)\n\t"
      :: "r"(BUF), "r"(CB), "r"(ENV0), "r"(RSP0 + 8), "r"(BASE)
      : "rax", "rcx", "rdx", "rbx", "r12", "r13", "r14", "cc", "memory");
}

int main(int argc, char **argv) {
  if (argc != 4) return 2;
  static unsigned char img[1 << 20]; FILE *f = fopen(argv[1], "rb"); if (!f) return 9;
  size_t np = fread(img, 1, sizeof img, f); fclose(f);
  uint64_t off[2], was[2];
  if (!(f = fopen(argv[2], "r"))) return 9;
  for (int i = 0; i < 2; i++) { char n[16]; unsigned long long o, w; if (fscanf(f, "%15s %llu %llu", n, &o, &w) != 3 || strcmp(n, i ? "k" : "size")) return 9; off[i] = o; was[i] = w; }
  fclose(f);
  for (int i = 0; i < 2; i++) { uint64_t v; if (off[i] + 8 > np) return 9; memcpy(&v, img + off[i], 8); if (v != was[i]) { fprintf(stderr, "the field at %llu has another value\n", (unsigned long long)off[i]); return 9; } }
  at(BASE, 1 << 20); at(ENVLO, ROOM); at(STKLO, ROOM); at(BUF, PAGE); at(CB, PAGE); at(OUT, PAGE); at(ARGS - 8 * MARK, PAGE); at(USER - 8 * MARK, PAGE);
  if (!(f = fopen(argv[3], "rb"))) return 9;
  uint64_t h[3]; const int all = PAGE / 8;
  static uint64_t a0[PAGE / 8], u0[PAGE / 8];
  while (fread(h, 8, 3, f) == 3) {
    uint64_t size = h[0], n = h[2]; unsigned char in[MARK];
    if (n > MARK || size > MARK || fread(in, 1, n, f) != n) return 9;
    if (mprotect((void *)BASE, 1 << 20, PROT_READ | PROT_WRITE)) return 9;
    memcpy((void *)BASE, img, np);
    for (int i = 0; i < 2; i++) memcpy((char *)BASE + off[i], &h[i], 8);
    if (mprotect((void *)BASE, 1 << 20, PROT_READ | PROT_EXEC)) return 9;
    for (uint64_t a = 0; a < ROOM; a += 8) { W(ENVLO + a) = PAT; W(STKLO + a) = PAT; }
    for (uint64_t a = 0; a < PAGE; a += 8) { W(BUF + a) = PAT; W(CB + a) = PAT; }
    for (int i = 0; i < all; i++) {
      int j = i - MARK;
      a0[i] = j < 0 ? PAT : j < (int)n ? in[j] : 0; u0[i] = j >= 0 && j < (int)size ? 0 : PAT;
      W(ARGS - 8 * MARK + 8 * i) = a0[i]; W(USER - 8 * MARK + 8 * i) = u0[i];
    }
    W(CB + 16) = ENVLO; W(CB + 24) = STKLO;
    W(ENV0) = ARGS; W(ENV0 + 8) = n; W(ENV0 + 16) = USER; W(ENV0 + 24) = size; W(OUT) = 0;
    fflush(stdout);
    pid_t pid = fork();
    if (pid == 0) { alarm(10); call(); _exit(0); }
    int st; if (pid < 0 || waitpid(pid, &st, 0) != pid) return 9;
    uint64_t s = W(CB); char v[32];
    if (WIFSIGNALED(st)) snprintf(v, sizeof v, "DIED%d", WTERMSIG(st));
    else if (W(OUT) != 1 || W(OUT + 16) != RSP0 + 8) strcpy(v, "NORETURN");
    else if (s < 4) strcpy(v, (const char *[]){"DONE", "FAULT", "OVF", "RES"}[s]);
    else strcpy(v, "STATUS?");
    printf("%s\t%lld\t%lld\t%lld\t%llu\t%llu\t", v, (long long)W(OUT + 8), (long long)W(BUF), (long long)W(BUF + 8), (unsigned long long)used(ENVLO, ENVLO + ROOM),
           (unsigned long long)used(STKLO, STKLO + ROOM));
    int any = 0;
    for (int i = 0; i < all; i++) {
      uint64_t x = W(ARGS - 8 * MARK + 8 * i), y = W(USER - 8 * MARK + 8 * i);
      if (x != a0[i]) printf("%sa%d:%lld", any++ ? "," : "", i - MARK, (long long)x);
      if (y != u0[i]) printf("%su%d:%lld", any++ ? "," : "", i - MARK, (long long)y);
    }
    printf("%s\n", any ? "" : "-");
  }
  return 0;
}
