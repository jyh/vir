/* steps_sudo.c: how many instructions does sudo's compiled unescape loop take? (PREDICTIONS-S4-SUDO-STEPS.md)
   usage: steps_sudo P.bin SITES.tsv JOBS.bin, as run_sudo.c reads them
   An interpreter: steps_crc.c with run_sudo.c's memory. From `enum { MOV` to `int main` its text is steps_crc.c's but for the lines that
   end in a plus sign in a comment (shl and sar by a constant), which steps_sudo.py checks. One step for each instruction, from the first
   one of the entry stub until the program is back at its return address; the caller's own call is not counted. Any encoding, address or flag that it does not know ends it with exit 9.
   prints: run_sudo.c's columns, and then the steps */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define BASE  0x200000000000ull
#define ENVLO 0x200100000000ull
#define ROOM  0x100000ull
#define ENV0  (ENVLO + ROOM - 32)
#define STKLO 0x200110000000ull
#define RSP0  (STKLO + ROOM - 8)
#define BUF   0x200120000000ull
#define CB    0x200130000000ull
#define ARGP  0x200200000000ull
#define USERP 0x200300000000ull
#define CELLS 2048                   /* a page of 0x4000 bytes, as run_sudo.c maps it */
#define MARK  512
#define RETURN 0x500000ull
#define PAT   0xa5a5a5a5a5a5a5a5ull

static void die(const char *why, uint64_t a) { fprintf(stderr, "steps_sudo: %s at %llx\n", why, (unsigned long long)a); exit(9); }

static uint64_t env[ROOM / 8], stk[ROOM / 8], buf[CELLS], cb[CELLS], arg[CELLS], usr[CELLS], R[16];
static int cf, zf, sf, of, known;                    /* which flags may be read */

static inline uint64_t *word(uint64_t a) {
  if (a & 7) die("an address that is not a multiple of 8", a);
  if (a - ENVLO < sizeof env) return env + (a - ENVLO) / 8;
  if (a - STKLO < sizeof stk) return stk + (a - STKLO) / 8;
  if (a - BUF < sizeof buf) return buf + (a - BUF) / 8;
  if (a - CB < sizeof cb) return cb + (a - CB) / 8;
  if (a - ARGP < sizeof arg) return arg + (a - ARGP) / 8;
  if (a - USERP < sizeof usr) return usr + (a - USERP) / 8;
  die("an address outside the layout", a); return 0;
}

enum { MOV, LEA, ADD, SUB, AND, CMP, TEST, IMUL, XOR, SHR, PUSH, POP, CALL, JMP, JCC, SETCC, RET };
enum { SHLI = 64, SARI };   /* + */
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
  else if (o == 0x89 || o == 0x01 || o == 0x29 || o == 0x21 || o == 0x39 || o == 0x85 || o == 0x31) {
    MODRM; x.op = o == 0x89 ? MOV : o == 0x01 ? ADD : o == 0x29 ? SUB : o == 0x21 ? AND : o == 0x39 ? CMP : o == 0x31 ? XOR : TEST; x.d = rm; x.dmem = mem; x.s = reg; }
  else if (o == 0x8b || o == 0x03 || o == 0x2b || o == 0x23 || o == 0x3b) {
    MODRM; x.op = o == 0x8b ? MOV : o == 0x03 ? ADD : o == 0x2b ? SUB : o == 0x23 ? AND : CMP; x.d = reg; x.s = rm; x.smem = mem; }
  else if (o == 0xd3) { MODRM; if (mem || (reg & 7) != 5) die("an unknown shift", a); x.op = SHR; x.d = rm; }
  else if (o == 0x8d) { MODRM; if (!mem) die("lea's operand", a); x.op = LEA; x.d = reg; x.smem = 1; }
  else if (o == 0x81 || o == 0x83) {
    int n = o == 0x81 ? 4 : 1; MODRM; int g = reg & 7;
    x.op = g == 0 ? ADD : g == 5 ? SUB : g == 4 ? AND : g == 7 ? CMP : 255; if (x.op == 255) die("an unknown instruction", a);
    x.d = rm; x.dmem = mem; x.simm = 1; x.imm = im(q, n); q += n; }
  else if (o == 0x05 || o == 0x2d || o == 0x25 || o == 0x3d) {
    x.op = o == 0x05 ? ADD : o == 0x2d ? SUB : o == 0x25 ? AND : CMP; x.d = 0; x.simm = 1; x.imm = im(q, 4); q += 4; }
  else if (o == 0xc1) { MODRM; int g = reg & 7; if (mem || (g != 4 && g != 7)) die("an unknown shift", a); x.op = g == 4 ? SHLI : SARI; x.d = rm; x.imm = *q++ & 63; }   /* + */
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
    case SHR: b = R[1] & 63; if (b) { R[x->d] >>= b; known = 0; } break;      /* the flags after a shift are not modelled: a read of one ends the run */
    case SHLI: if (x->imm) { R[x->d] <<= x->imm; known = 0; } break;   /* + */
    case SARI: if (x->imm) { R[x->d] = (uint64_t)((int64_t)R[x->d] >> x->imm); known = 0; } break;   /* + */
    default:
      a = x->dmem ? *word(ea(x)) : R[x->d]; b = x->simm ? (uint64_t)x->imm : x->smem ? *word(ea(x)) : R[x->s];
      known = ALLFLAGS; __int128 w;
      if (x->op == ADD) { w = (__int128)(int64_t)a + (int64_t)b; v = a + b; cf = v < a; }
      else if (x->op == SUB || x->op == CMP) { w = (__int128)(int64_t)a - (int64_t)b; v = a - b; cf = a < b; }
      else if (x->op == IMUL) { w = (__int128)(int64_t)a * (int64_t)b; v = a * b; cf = w != (int64_t)v; known = 3; }
      else { v = x->op == XOR ? a ^ b : a & b; w = (int64_t)v; cf = 0; }
      of = w != (int64_t)v; zf = v == 0; sf = v >> 63;
      if (x->op != CMP && x->op != TEST) { if (x->dmem) *word(ea(x)) = v; else R[x->d] = v; }
  }
  return next;
}

static uint64_t used(const uint64_t *w, uint64_t n) { for (uint64_t i = 0; i < n; i++) if (w[i] != PAT) return 8 * (n - i); return 0; }

int main(int argc, char **argv) {
  if (argc != 4) return 2;
  size_t np; uint8_t *P = slurp(argv[1], &np);
  I *ip = calloc(np, sizeof(I));
  uint64_t off[2], was[2], h[3]; FILE *f = fopen(argv[2], "r"); if (!f) return 9;
  for (int i = 0; i < 2; i++) { char n[16]; unsigned long long o, w; if (fscanf(f, "%15s %llu %llu", n, &o, &w) != 3 || strcmp(n, i ? "k" : "size")) return 9; off[i] = o; was[i] = w; }
  fclose(f);
  for (int i = 0; i < 2; i++) if (off[i] + 8 > np || memcmp(P + off[i], &was[i], 8)) die("a field with another value", off[i]);
  if (!(f = fopen(argv[3], "rb"))) return 9;
  static uint64_t a0[CELLS], u0[CELLS];
  while (fread(h, 8, 3, f) == 3) {
    uint64_t size = h[0], n = h[2]; unsigned char in[MARK];
    if (n > MARK || size > MARK || fread(in, 1, n, f) != n) return 9;
    for (int i = 0; i < 2; i++) { memcpy(P + off[i], &h[i], 8); ip[off[i] - 2].len = 0; }        /* the field of a 10-byte mov: decode it again */
    memset(env, 0xa5, sizeof env); memset(stk, 0xa5, sizeof stk); memset(buf, 0xa5, sizeof buf); memset(cb, 0xa5, sizeof cb);
    for (int i = 0; i < CELLS; i++) {
      int j = i - MARK;
      arg[i] = a0[i] = j < 0 ? PAT : j < (int)n ? in[j] : 0; usr[i] = u0[i] = j >= 0 && j < (int)size ? 0 : PAT;
    }
    cb[2] = ENVLO; cb[3] = STKLO; *word(ENV0) = ARGP + 8 * MARK; *word(ENV0 + 8) = n; *word(ENV0 + 16) = USERP + 8 * MARK; *word(ENV0 + 24) = size;
    for (int i = 0; i < 16; i++) R[i] = 0x1111111111111111ull * i;
    R[13] = R[1] = R[2] = PAT; R[14] = BUF; R[3] = CB; R[12] = ENV0; R[4] = RSP0; *word(RSP0) = RETURN; known = 0;
    uint64_t pc = BASE, steps = 0;
    while (pc != RETURN) {
      uint64_t k = pc - BASE; if (k >= np) die("no code", pc);
      I *x = ip + k; if (!x->len) *x = decode(P + k, pc);
      pc = run1(x, pc);
      if (++steps > 2000000000ull) die("no answer after 2e9 steps", pc);
    }
    if (cb[0] > 3) die("a status", cb[0]);
    if (R[4] != RSP0 + 8) die("rsp at the return", R[4]);
    printf("%s\t%lld\t%lld\t%lld\t%llu\t%llu\t", (const char *[]){"DONE", "FAULT", "OVF", "RES"}[cb[0]], (long long)R[13], (long long)buf[0], (long long)buf[1],
           (unsigned long long)used(env, ROOM / 8), (unsigned long long)used(stk, ROOM / 8));
    int any = 0;
    for (int i = 0; i < CELLS; i++) {
      if (arg[i] != a0[i]) printf("%sa%d:%lld", any++ ? "," : "", i - MARK, (long long)arg[i]);
      if (usr[i] != u0[i]) printf("%su%d:%lld", any++ ? "," : "", i - MARK, (long long)usr[i]);
    }
    printf("%s\t%llu\n", any ? "" : "-", (unsigned long long)steps);
  }
  return 0;
}
