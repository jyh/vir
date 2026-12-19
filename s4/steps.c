/* steps.c: how many instructions does the assembled DEFLATE program take? (PREDICTIONS-S4-DEFLATE-TIME.md, TM6 and TM7)
   usage: steps P.bin H.bin OUTDIR JOBS.tsv      JOBS line: name TAB path TAB lit(0|1) TAB OUTMAX, as run.c reads it
   An interpreter. It decodes the machine code's own bytes, runs them on a memory image that is run.c's, field by field, and counts one step for each
   instruction. It stops at the loop head H when the mode cell says DONE or REJECT. Any encoding, address or flag that it does not know ends it with exit 9.
   prints: name lit verdict m reason iterations steps  then for each mode seen: mode:iterations:longest  (an iteration is from H to the next visit to H)
   The output of a DONE stream is written to OUTDIR/name.lit.bin, so that it can be compared with the processor's. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define BASE 0x200000000000ull
#define HH   0x200001000000ull
#define ENVLO 0x200100000000ull
#define ROOM 0x10000ull
#define ENV0 (ENVLO + ROOM - 16)
#define STKLO 0x200110000000ull
#define RSP0 (STKLO + ROOM - 8)
#define BUF  0x200120000000ull
#define CB   0x200130000000ull
#define REGION 0x200200000000ull

static const int LBASE[29] = {3,4,5,6,7,8,9,10,11,13,15,17,19,23,27,31,35,43,51,59,67,83,99,115,131,163,195,227,258};
static const int LEXTRA[29] = {0,0,0,0,0,0,0,0,1,1,1,1,2,2,2,2,3,3,3,3,4,4,4,4,5,5,5,5,0};
static const int DBASE[30] = {1,2,3,4,5,7,9,13,17,25,33,49,65,97,129,193,257,385,513,769,1025,1537,2049,3073,4097,6145,8193,12289,16385,24577};
static const int DEXTRA[30] = {0,0,0,0,1,1,2,2,3,3,4,4,5,5,6,6,7,7,8,8,9,9,10,10,11,11,12,12,13,13};
static const int ORDER[19] = {16,17,18,0,8,7,9,6,10,5,11,4,12,3,13,2,14,1,15};

static void die(const char *why, uint64_t a) { fprintf(stderr, "steps: %s at %llx\n", why, (unsigned long long)a); exit(9); }

static uint64_t env[ROOM / 8], stk[ROOM / 8 + 1], buf[512], cb[4], *cell, ncell, R[16];
static int cf, zf, sf, of, known;                    /* imul leaves zf and sf undefined: known says which flags may be read */

static inline uint64_t *word(uint64_t a) {
  if (a & 7) die("an address that is not a multiple of 8", a);
  if (a - REGION < ncell * 8) return cell + (a - REGION) / 8;
  if (a - BUF < sizeof buf) return buf + (a - BUF) / 8;
  if (a - ENVLO < ROOM) return env + (a - ENVLO) / 8;
  if (a - STKLO < ROOM + 8) return stk + (a - STKLO) / 8;
  if (a - CB < sizeof cb) return cb + (a - CB) / 8;
  die("an address outside the layout", a); return 0;
}

enum { MOV, LEA, ADD, SUB, AND, CMP, TEST, IMUL, PUSH, POP, CALL, JMP, JCC, SETCC, RET };
typedef struct { uint8_t op, cc, len, d, s, base, idx, sc, dmem, smem, simm; int64_t imm, disp; } I;   /* register 16 = none */

static int64_t im(const uint8_t *p, int n) { int64_t v = 0; memcpy(&v, p, n); return n == 4 ? (int32_t)v : n == 1 ? (int8_t)v : v; }

/* decode the instruction at p, in the forms that the assembler uses */
static I decode(const uint8_t *p, uint64_t a) {
  I x; memset(&x, 0, sizeof x); x.base = x.idx = 16; x.sc = 1;
  const uint8_t *q = p; int rex = 0;
  if ((*q & 0xf0) == 0x40) rex = *q++;
  int W = rex >> 3 & 1, rr = rex >> 2 & 1, rx = rex >> 1 & 1, rb = rex & 1, o = *q++, two = 0, mod, reg, rm, mem = 0;
#define MODRM { mod = *q >> 6; reg = (*q >> 3 & 7) | rr << 3; rm = *q++ & 7; mem = mod != 3; \
    if (mem) { if (rm == 4) { x.sc = 1 << (*q >> 6); x.idx = (*q >> 3 & 7) | rx << 3; if (x.idx == 4) x.idx = 16; x.base = (*q & 7) | rb << 3; \
        if (mod == 0 && (*q & 7) == 5) x.base = 16; q++; } else { if (mod == 0 && rm == 5) die("a rip-relative operand", a); x.base = rm | rb << 3; } \
      if (mod == 1) { x.disp = im(q, 1); q += 1; } else if (mod == 2 || (mod == 0 && x.base == 16)) { x.disp = im(q, 4); q += 4; } } else rm |= rb << 3; }
  if (o == 0x0f) { two = 1; o = *q++; }
  if (two) {
    if ((o & 0xf0) == 0x80) { x.op = JCC; x.cc = o & 15; x.imm = im(q, 4); q += 4; }
    else if ((o & 0xf0) == 0x90) { MODRM; if (mem || (rm > 3 && !rex)) die("setcc's operand", a); x.op = SETCC; x.cc = o & 15; x.d = rm; }
    else if (o == 0xaf && W) { MODRM; x.op = IMUL; x.d = reg; x.s = rm; x.smem = mem; }
    else die("an unknown instruction", a);
  } else if ((o & 0xf8) == 0x50 || (o & 0xf8) == 0x58) { x.op = o & 8 ? POP : PUSH; x.d = (o & 7) | rb << 3; }
  else if (o == 0xe8 || o == 0xe9) { x.op = o == 0xe8 ? CALL : JMP; x.imm = im(q, 4); q += 4; }
  else if (o == 0xc3) x.op = RET;
  else if (!W) die("an instruction that is not 64-bit", a);
  else if ((o & 0xf8) == 0xb8) { x.op = MOV; x.d = (o & 7) | rb << 3; x.simm = 1; x.imm = im(q, 8); q += 8; }
  else if (o == 0xc7) { MODRM; if (reg & 7) die("an unknown instruction", a); x.op = MOV; x.d = rm; x.dmem = mem; x.simm = 1; x.imm = im(q, 4); q += 4; }
  else if (o == 0x89 || o == 0x01 || o == 0x29 || o == 0x21 || o == 0x39 || o == 0x85) {
    MODRM; x.op = o == 0x89 ? MOV : o == 0x01 ? ADD : o == 0x29 ? SUB : o == 0x21 ? AND : o == 0x39 ? CMP : TEST; x.d = rm; x.dmem = mem; x.s = reg; }
  else if (o == 0x8b || o == 0x03 || o == 0x2b || o == 0x23 || o == 0x3b) {
    MODRM; x.op = o == 0x8b ? MOV : o == 0x03 ? ADD : o == 0x2b ? SUB : o == 0x23 ? AND : CMP; x.d = reg; x.s = rm; x.smem = mem; }
  else if (o == 0x8d) { MODRM; if (!mem) die("lea's operand", a); x.op = LEA; x.d = reg; x.smem = 1; }
  else if (o == 0x81 || o == 0x83) {
    int n = o == 0x81 ? 4 : 1; MODRM; int g = reg & 7;
    x.op = g == 0 ? ADD : g == 5 ? SUB : g == 4 ? AND : g == 7 ? CMP : 255; if (x.op == 255) die("an unknown instruction", a);
    x.d = rm; x.dmem = mem; x.simm = 1; x.imm = im(q, n); q += n; }
  else if (o == 0x05 || o == 0x2d || o == 0x25 || o == 0x3d) {
    x.op = o == 0x05 ? ADD : o == 0x2d ? SUB : o == 0x25 ? AND : CMP; x.d = 0; x.simm = 1; x.imm = im(q, 4); q += 4; }
  else die("an unknown instruction", a);
  x.len = q - p;
  return x;
}

static inline uint64_t ea(const I *x) { return (x->base < 16 ? R[x->base] : 0) + (x->idx < 16 ? R[x->idx] * x->sc : 0) + x->disp; }
static inline void push(uint64_t v) { R[4] -= 8; *word(R[4]) = v; }
static inline uint64_t pop(void) { uint64_t v = *word(R[4]); R[4] += 8; return v; }
static int cond(int c, uint64_t a) {
  if (!(known >> (c >> 1) & 1)) die("a flag that is undefined", a);
  int v = c >> 1 == 0 ? of : c >> 1 == 1 ? cf : c >> 1 == 2 ? zf : c >> 1 == 3 ? cf | zf : c >> 1 == 4 ? sf : c >> 1 == 6 ? sf != of : c >> 1 == 7 ? zf || sf != of : 2;
  if (v == 2) die("a condition on the parity flag", a);
  return v ^ (c & 1);
}
#define ALLFLAGS 0xdf                                /* every condition but p and np */

static uint8_t *slurp(const char *p, size_t *n) {
  FILE *f = fopen(p, "rb"); if (!f) { perror(p); exit(9); }
  fseek(f, 0, SEEK_END); *n = ftell(f); fseek(f, 0, SEEK_SET);
  uint8_t *b = calloc(*n + 16, 1); if (fread(b, 1, *n, f) != *n) exit(9); fclose(f); return b;
}

/* run the instruction x, which stands at pc: the address of the next one */
static uint64_t run1(const I *x, uint64_t pc) {
  uint64_t next = pc + x->len, b, a, v;
  switch (x->op) {
    case MOV: v = x->simm ? (uint64_t)x->imm : x->smem ? *word(ea(x)) : R[x->s]; if (x->dmem) *word(ea(x)) = v; else R[x->d] = v; break;
    case LEA: R[x->d] = ea(x); break;
    case PUSH: push(R[x->d]); break;
    case POP: v = pop(); R[x->d] = v; break;
    case CALL: push(next); next += x->imm; break;
    case JMP: next += x->imm; break;
    case JCC: if (cond(x->cc, pc)) next += x->imm; break;
    case SETCC: R[x->d] = (R[x->d] & ~0xffull) | cond(x->cc, pc); break;
    case RET: next = pop(); break;
    default:
      a = x->dmem ? *word(ea(x)) : R[x->d]; b = x->simm ? (uint64_t)x->imm : x->smem ? *word(ea(x)) : R[x->s];
      known = ALLFLAGS; __int128 w;
      if (x->op == ADD) { w = (__int128)(int64_t)a + (int64_t)b; v = a + b; cf = v < a; }
      else if (x->op == SUB || x->op == CMP) { w = (__int128)(int64_t)a - (int64_t)b; v = a - b; cf = a < b; }
      else if (x->op == IMUL) { w = (__int128)(int64_t)a * (int64_t)b; v = a * b; cf = w != (int64_t)v; known = 3; }
      else { v = a & b; w = (int64_t)v; cf = 0; }
      of = w != (int64_t)v; zf = v == 0; sf = v >> 63;
      if (x->op != CMP && x->op != TEST) { if (x->dmem) *word(ea(x)) = v; else R[x->d] = v; }
  }
  return next;
}

#ifndef STEPS_CORE                                   /* steps_router.c has a main of its own */
int main(int argc, char **argv) {
  if (argc != 5) return 2;
  size_t np, nh; uint8_t *P = slurp(argv[1], &np), *H = slurp(argv[2], &nh);
  I *ip = calloc(np, sizeof(I)), *ih = calloc(nh, sizeof(I));
  FILE *j = fopen(argv[4], "r"); if (!j) return 9;
  char line[4096];
  while (fgets(line, sizeof line, j)) {
    char *name = strtok(line, "\t"), *path = strtok(0, "\t"), *lit = strtok(0, "\t"), *oms = strtok(0, "\t\n");
    size_t n; uint8_t *in = slurp(path, &n); uint64_t om = strtoull(oms, 0, 10), X = 2080 + n + om + 1393;
    ncell = n + om + 3473 + 153; cell = calloc(ncell, 8);
    memset(env, 0xa5, sizeof env); memset(stk, 0xa5, sizeof stk); memset(buf, 0, sizeof buf); memset(cb, 0, sizeof cb);
    cell[15] = n; cell[16] = om; cell[17] = lit[0] == '1'; cell[2079] = X;
    for (size_t i = 0; i < n; i++) cell[2080 + i] = in[i];
    for (int i = 0; i < 29; i++) { cell[X + 16 + i] = LBASE[i]; cell[X + 45 + i] = LEXTRA[i]; }
    for (int i = 0; i < 30; i++) { cell[X + 74 + i] = DBASE[i]; cell[X + 104 + i] = DEXTRA[i]; }
    for (int i = 0; i < 19; i++) cell[X + 134 + i] = ORDER[i];
    cb[2] = ENVLO; cb[3] = STKLO; *word(ENV0) = REGION; *word(ENV0 + 8) = ncell;
    for (int i = 0; i < 16; i++) R[i] = 0x1111111111111111ull * i;
    R[14] = BUF; R[3] = CB; R[12] = ENV0; R[4] = RSP0 + 8; known = 0;
    uint64_t pc = HH, steps = 0, iters = 0, t0 = 0, cnt[100] = {0}, most[100] = {0}; int64_t mode = cell[0];
    for (;;) {
      if (pc == HH && steps) {
        uint64_t t = steps - t0; if (mode < 0 || mode > 99) die("a mode", mode);
        iters++; cnt[mode]++; if (t > most[mode]) most[mode] = t;
        t0 = steps; mode = cell[0];
      }
      if (pc == HH && (mode == 98 || mode == 99)) break;
      I *x = 0; uint64_t k;
      if ((k = pc - BASE) < np) { x = ip + k; if (!x->len) *x = decode(P + k, pc); }
      else if ((k = pc - HH) < nh) { x = ih + k; if (!x->len) *x = decode(H + k, pc); }
      else die("no code", pc);
      steps++;
      pc = run1(x, pc);
      if (steps > 40000000000ull) die("no answer after 4e10 steps", pc);
    }
    uint64_t m = cell[3];
    printf("%s\t%s\t%s\t%llu\t%lld\t%llu\t%llu", name, lit, mode == 98 ? "DONE" : "REJECT", (unsigned long long)m, (long long)cell[14], (unsigned long long)iters, (unsigned long long)steps);
    for (int i = 0; i < 100; i++) if (cnt[i]) printf("\t%d:%llu:%llu", i, (unsigned long long)cnt[i], (unsigned long long)most[i]);
    printf("\n");
    if (mode == 98) {
      char o[4096]; snprintf(o, sizeof o, "%s/%s.%s.bin", argv[3], name, lit);
      FILE *f = fopen(o, "wb"); if (!f) return 9;
      for (uint64_t i = 0; i < m; i++) fputc((int)cell[2080 + n + i], f);
      fclose(f);
    }
    free(cell); free(in);
  }
  return 0;
}
#endif
