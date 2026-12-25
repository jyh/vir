/* run_wrap.c (STATUS-vir row 1000, PREDICTIONS-WRAPPER addendum 6, WR6): call the wrapper of `crc32_wrapped`, as bytes, from C.
   usage: run_wrap PROGRAM.bin WRAPPER.bin TABLE.txt JOBS.bin MODE
     PROGRAM  the committed image of crc32_x86_fn's program, mapped at BASE; WRAPPER the wrapper's bytes, mapped at WRAP = BASE - 0x10000
     MODE     apart: buf and the work area in two mappings, each followed by a page of no access; over: buf at w + 4504, the cells' first byte (WX4)
     JOBS     for each call, little-endian: crc (8 bytes), len (8 bytes), then len bytes
   Each call runs in a child: (a) through the C prototype below, so that clang makes the call; then the buffer and the table are compared with
   what was put there, both are put back, and (b) through wrap_call.s's regcall, which records rbx, rbp, r12 to r15 and rsp after the return.
   prints, for each call: verdict answer(a) answer(b) kept(b: six bits, rbx rbp r12 r13 r14 r15) rsp_kept(b) r12(b) buf_same(a) table_same(a) us */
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
#define WRAP (BASE - 0x10000ull)
#define OUT  0x200140000000ull
#define PAGE 0x4000ull
#define PAT  0xa5a5a5a5a5a5a5a5ull
#define W(a) (*(volatile uint64_t *)(a))

typedef uint64_t (*crc_fn)(uint64_t crc, const unsigned char *buf, size_t len, uint64_t *work);
static crc_fn const crc32_z_proved = (crc_fn)(uintptr_t)WRAP;
uint64_t regcall(uint64_t fn, uint64_t crc, const unsigned char *buf, uint64_t len, uint64_t *work, uint64_t *rec);
static const uint64_t canary[6] = {0x1111111111111111ull, 0x2222222222222222ull, 0x3333333333333333ull,
                                   0x4444444444444444ull, 0x5555555555555555ull, 0x6666666666666666ull};

static void *at(uint64_t a, size_t n, int shared) {
  void *p = mmap((void *)a, n, PROT_READ | PROT_WRITE, (shared ? MAP_SHARED : MAP_PRIVATE) | MAP_ANON, -1, 0);   /* never MAP_FIXED */
  if (p != (void *)a) { fprintf(stderr, "address %llx is taken\n", (unsigned long long)a); exit(9); }
  return p;
}
/* n bytes, then a page of no access */
static unsigned char *guarded(size_t n) {
  size_t m = (n + PAGE - 1) / PAGE * PAGE;
  unsigned char *p = mmap(NULL, m + PAGE, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON, -1, 0);
  if (p == MAP_FAILED || mprotect(p + m, PAGE, PROT_NONE)) exit(9);
  return p;
}
static void load(const char *path, uint64_t a, size_t room) {
  FILE *f = fopen(path, "rb"); if (!f) exit(9);
  size_t n = fread((void *)a, 1, room, f); fclose(f);
  if (n == 0 || n == room) exit(9);
  if (mprotect((void *)a, room, PROT_READ | PROT_EXEC)) exit(9);
}
static double now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return t.tv_sec * 1e6 + t.tv_nsec * 1e-3; }

int main(int argc, char **argv) {
  if (argc != 6) return 2;
  int over = !strcmp(argv[5], "over");
  if (!over && strcmp(argv[5], "apart")) return 2;
  at(BASE, 1 << 20, 0); load(argv[1], BASE, 1 << 20);
  at(WRAP, 0x10000, 0); load(argv[2], WRAP, 0x10000);
  at(OUT, PAGE, 1);
  uint64_t tab[256]; FILE *f = fopen(argv[3], "r"); if (!f) return 9;
  for (int i = 0; i < 256; i++) { unsigned long long v; if (fscanf(f, "%llu", &v) != 1) return 9; tab[i] = v; }
  fclose(f);
  if (!(f = fopen(argv[4], "rb"))) return 9;
  uint64_t h[2];
  while (fread(h, 8, 2, f) == 2) {
    uint64_t crc = h[0], len = h[1];
    unsigned char *in = malloc(len + 1); if (fread(in, 1, len, f) != len) return 9;
    for (int i = 0; i < 16; i++) W(OUT + 8 * i) = 0;
    fflush(stdout);
    double t0 = now(); pid_t pid = fork();
    if (pid == 0) {
      alarm(60);
      size_t wn = 4504 + 8 * (len + 1);
      uint64_t *w = (uint64_t *)guarded(wn);
      unsigned char *buf = over ? (unsigned char *)w + 4504 : guarded(len ? len : 1);
      for (size_t i = 0; i < wn / 8; i++) w[i] = PAT;
      for (int i = 0; i < 256; i++) w[i] = tab[i];
      memcpy(buf, in, len);
      uint64_t v = crc32_z_proved(crc, buf, len, w);
      W(OUT) = v; W(OUT + 8) = 1;
      W(OUT + 16) = !memcmp(buf, in, len);
      int same = 1; for (int i = 0; i < 256; i++) same &= w[i] == tab[i];
      W(OUT + 24) = same;
      for (size_t i = 0; i < wn / 8; i++) w[i] = PAT;
      for (int i = 0; i < 256; i++) w[i] = tab[i];
      memcpy(buf, in, len);
      uint64_t rec[8] = {0};
      uint64_t u = regcall(WRAP, crc, buf, len, w, rec);
      uint64_t kept = 0; for (int i = 0; i < 6; i++) kept |= (uint64_t)(rec[i] == canary[i]) << i;
      W(OUT + 32) = u; W(OUT + 40) = 1; W(OUT + 48) = kept; W(OUT + 56) = rec[6] == rec[7]; W(OUT + 64) = rec[2];
      _exit(0);
    }
    int st; if (pid < 0 || waitpid(pid, &st, 0) != pid) return 9;
    double t = now() - t0; char vd[32];
    if (WIFSIGNALED(st)) snprintf(vd, sizeof vd, "DIED%d", WTERMSIG(st));
    else if (W(OUT + 8) != 1 || W(OUT + 40) != 1) strcpy(vd, "NORETURN");
    else strcpy(vd, "RETURNED");
    printf("%s\t%llu\t%llu\t%llu\t%llu\t%llu\t%llu\t%llu\t%.0f\n", vd, (unsigned long long)W(OUT), (unsigned long long)W(OUT + 32),
           (unsigned long long)W(OUT + 48), (unsigned long long)W(OUT + 56), (unsigned long long)W(OUT + 64), (unsigned long long)W(OUT + 16),
           (unsigned long long)W(OUT + 24), t);
    free(in);
  }
  return 0;
}
