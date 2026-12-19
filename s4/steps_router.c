/* steps_router.c: how many instructions does the assembled router take? (PREDICTIONS-S4-ROUTER-TIME.md, RT5 to RT7)
   usage: steps_router P.bin WORLDS.tsv ENVROOM STKROOM, as run_router.c reads them
   The interpreter of steps.c, on a memory image that is run_router.c's, field by field. One step for each instruction, from the first one of the entry
   stub until the program is back at its return address; the caller's own call is not counted.
   prints: the columns of run_router.c but `outside`, which says ok (an access outside the layout ends the interpreter), and then the steps */
#define STEPS_CORE
#include "steps.c"

#define RETURN 0x500000ull
#define CELLS 87
#define PAT 0xa5a5a5a5a5a5a5a5ull

static uint64_t used(const uint64_t *w, uint64_t n) {   /* bytes from the lowest word that is not the pattern up to the top */
  for (uint64_t i = 0; i < n; i++) if (w[i] != PAT) return 8 * (n - i);
  return 0;
}

int main(int argc, char **argv) {
  if (argc != 5) return 2;
  size_t np; uint8_t *P = slurp(argv[1], &np);
  I *ip = calloc(np, sizeof(I));
  uint64_t envroom = strtoull(argv[3], 0, 10), stkroom = strtoull(argv[4], 0, 10);
  FILE *f = fopen(argv[2], "r"); if (!f) return 9;
  static char line[1 << 14];
  static uint64_t region[CELLS]; cell = region; ncell = CELLS;
  while (fgets(line, sizeof line, f)) {
    char *name = strtok(line, "\t"), *cls = strtok(0, "\t"), *q = strtok(0, "\t\n");
    uint64_t in[CELLS];
    if (!cls || !q) return 9;
    for (int i = 0; i < CELLS; i++) { char *e; in[i] = region[i] = (uint64_t)strtoll(q, &e, 10); if (e == q) return 9; q = e; }
    memset(env, 0xa5, sizeof env); memset(stk, 0xa5, sizeof stk); memset(buf, 0xa5, sizeof buf); memset(cb, 0xa5, sizeof cb);
    cb[2] = ENV0 - envroom; cb[3] = RSP0 - stkroom; *word(ENV0) = REGION; *word(ENV0 + 8) = CELLS;
    for (int i = 0; i < 16; i++) R[i] = 0x1111111111111111ull * i;
    R[13] = R[1] = R[2] = PAT;
    R[14] = BUF; R[3] = CB; R[12] = ENV0; R[4] = RSP0; *word(RSP0) = RETURN; known = 0;
    uint64_t pc = BASE, steps = 0;
    while (pc != RETURN) {
      uint64_t k = pc - BASE; if (k >= np) die("no code", pc);
      I *x = ip + k; if (!x->len) *x = decode(P + k, pc);
      pc = run1(x, pc);
      if (++steps > 100000) die("no answer after 100000 steps", pc);
    }
    const char *v[] = {"DONE", "FAULT", "OVF", "RES"};
    if (cb[0] > 3) die("a status", cb[0]);
    uint64_t nb = 0; for (uint64_t i = 0; i < 512; i++) if (buf[i] != PAT) nb = i + 1;
    printf("%s\t%s\t%llu\t%lld\t%lld\t%s\t%llu\t%llu\t%llu\t%lld\tok\t", name, v[cb[0]], (unsigned long long)R[13], (long long)buf[0], (long long)buf[1],
           R[4] == RSP0 + 8 ? "ok" : "BAD", (unsigned long long)used(env, ROOM / 8), (unsigned long long)used(stk, ROOM / 8), (unsigned long long)nb, (long long)region[1]);
    int any = 0;
    for (int i = 0; i < CELLS; i++) if (region[i] != in[i]) printf("%s%d:%lld", any++ ? "," : "", i, (long long)region[i]);
    printf("%s\t%llu\n", any ? "" : "-", (unsigned long long)steps);
  }
  return 0;
}
