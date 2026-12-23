/* run_crc.c: call the assembled crc32_z (STATUS-vir row 986) once for each buffer. Build for x86-64; on an Apple-silicon Mac it runs under Rosetta 2.
   usage: run_crc P.bin SITES.tsv TABLE.txt JOBS.bin [BADENTRY]
     SITES   two lines, crc and len: the offset in the image of the 8-byte field that `mov rax, imm` loads, and the value that the image has there
     TABLE   the 256 entries of the CRC table, as the theorem's premise has them (tl_crc32_cv_crc_table_init); BADENTRY: this one gets its low bit flipped
     JOBS    for each call, little-endian: crc (8 bytes), len (8 bytes), addlen (8 bytes: the patched value is len + addlen), then len bytes
   prints, for each call: verdict r13 answer env_used stack_used unchanged(0|1) microseconds
   The state at the call is S3.DriverCall's: rip = base, r14 = BUF, rbx = CB, r12 = env0, rsp = rsp0, [rsp0] = the return address, [CB + 16] = envLo,
   [CB + 24] = stkLo, and at env0 the four words of the two capabilities: the table's address, 256, the buffer's address, its length in cells.
   A cell is a 64-bit word: one byte of the buffer, or one entry of the table. Each call runs in a child on shared memory. */
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/wait.h>
#include <time.h>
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
#define TAB   0x200200000000ull
#define DATA  0x200300000000ull
#define PAGE  0x4000ull
#define PAT   0xa5a5a5a5a5a5a5a5ull
#define W(a) (*(volatile uint64_t *)(a))

static void *at(uint64_t a, size_t n) {
  void *p = mmap((void *)a, n, PROT_READ | PROT_WRITE, MAP_SHARED | MAP_ANON, -1, 0);   /* never MAP_FIXED: it replaces what is there */
  if (p != (void *)a) { fprintf(stderr, "address %llx is taken\n", (unsigned long long)a); exit(9); }
  return p;
}
static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec * 1e6 + t.tv_nsec * 1e-3; }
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
  if (argc != 5 && argc != 6) return 2;
  static unsigned char img[1 << 20]; FILE *f = fopen(argv[1], "rb"); if (!f) return 9;
  size_t np = fread(img, 1, sizeof img, f); fclose(f);
  uint64_t off[2], was[2];
  if (!(f = fopen(argv[2], "r"))) return 9;
  for (int i = 0; i < 2; i++) { char n[16]; unsigned long long o, w; if (fscanf(f, "%15s %llu %llu", n, &o, &w) != 3 || strcmp(n, i ? "len" : "crc")) return 9; off[i] = o; was[i] = w; }
  fclose(f);
  for (int i = 0; i < 2; i++) { uint64_t v; if (off[i] + 8 > np) return 9; memcpy(&v, img + off[i], 8); if (v != was[i]) { fprintf(stderr, "the field at %llu has another value\n", (unsigned long long)off[i]); return 9; } }
  uint64_t tab[256];
  if (!(f = fopen(argv[3], "r"))) return 9;
  for (int i = 0; i < 256; i++) { unsigned long long v; if (fscanf(f, "%llu", &v) != 1) return 9; tab[i] = v; }
  fclose(f);
  if (argc == 6) tab[atoi(argv[5])] ^= 1;
  at(BASE, 1 << 20); at(ENVLO, ROOM); at(STKLO, ROOM); at(BUF, PAGE); at(CB, PAGE); at(OUT, PAGE); at(TAB, PAGE);
  if (!(f = fopen(argv[4], "rb"))) return 9;
  uint64_t h[3];
  while (fread(h, 8, 3, f) == 3) {
    uint64_t crc = h[0], len = h[1], arg[2] = {crc, len + h[2]}, bytes = (len * 8 + 2 * PAGE - 1) / PAGE * PAGE;
    unsigned char *in = malloc(len + 1); if (fread(in, 1, len, f) != len) return 9;
    at(DATA, bytes);
    if (mprotect((void *)BASE, 1 << 20, PROT_READ | PROT_WRITE)) return 9;
    memcpy((void *)BASE, img, np);
    for (int i = 0; i < 2; i++) memcpy((char *)BASE + off[i], &arg[i], 8);
    if (mprotect((void *)BASE, 1 << 20, PROT_READ | PROT_EXEC)) return 9;
    for (uint64_t a = 0; a < ROOM; a += 8) { W(ENVLO + a) = PAT; W(STKLO + a) = PAT; }
    for (uint64_t a = 0; a < PAGE; a += 8) { W(BUF + a) = PAT; W(CB + a) = PAT; }
    for (int i = 0; i < 256; i++) W(TAB + 8 * i) = tab[i];
    for (uint64_t i = 0; i < len; i++) W(DATA + 8 * i) = in[i];      /* a buffer of length 0 is one cell that holds 0 */
    W(CB + 16) = ENVLO; W(CB + 24) = STKLO;
    W(ENV0) = TAB; W(ENV0 + 8) = 256; W(ENV0 + 16) = DATA; W(ENV0 + 24) = len ? len : 1; W(OUT) = 0;
    fflush(stdout);
    double t0 = now(); pid_t pid = fork();
    if (pid == 0) { alarm(60); call(); _exit(0); }
    int st; if (pid < 0 || waitpid(pid, &st, 0) != pid) return 9;
    double t = now() - t0; uint64_t s = W(CB); char v[32];
    if (WIFSIGNALED(st)) snprintf(v, sizeof v, "DIED%d", WTERMSIG(st));
    else if (W(OUT) != 1 || W(OUT + 16) != RSP0 + 8) strcpy(v, "NORETURN");
    else if (s < 4) strcpy(v, (const char *[]){"DONE", "FAULT", "OVF", "RES"}[s]);
    else strcpy(v, "STATUS?");
    int same = 1;
    for (int i = 0; i < 256; i++) same &= W(TAB + 8 * i) == tab[i];
    for (uint64_t i = 0; i < len; i++) same &= W(DATA + 8 * i) == in[i];
    printf("%s\t%lld\t%llu\t%llu\t%llu\t%d\t%.0f\n", v, (long long)W(OUT + 8), (unsigned long long)W(BUF), (unsigned long long)used(ENVLO, ENVLO + ROOM),
           (unsigned long long)used(STKLO, STKLO + ROOM), same, t);
    munmap((void *)DATA, bytes); free(in);
  }
  return 0;
}
