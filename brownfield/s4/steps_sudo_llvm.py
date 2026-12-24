#!/usr/bin/env python3
"""steps_sudo_llvm.py WORK: a second count of the instructions in sudo's compiled loop, by another decoder and other rules (row 1044, the non-author read of
RESULTS-S4-SUDO-STEPS.md). LLVM's disassembly of s4/image/sudo-fixedj.P.bin is translated to one C function, one statement for each instruction, by the rules below; nothing is
taken from steps_crc.c or steps_sudo.c. Only the start state (run_sudo.c's layout) is the same. It runs on the job files that `steps_sudo.py WORK` leaves in WORK, and
compares each run's record with the processor's (run_sudo, from the same WORK) and each count with S4-SUDO-STEPS.tsv. Control: with every `shl` one place short, records and
counts must differ. Exit 0 iff all of that holds. macOS (cc, objdump). About 20 seconds.
It refuses any instruction, operand or jump target that it has no rule for, and stops if a flag is read after a shift."""
import os, re, subprocess, sys
from concurrent.futures import ThreadPoolExecutor

here = os.path.dirname(os.path.abspath(__file__))
work = os.path.abspath(sys.argv[1])
IMG = f'{here}/image/sudo-fixedj'
FIELD = {81: 'ISIZE', 126: 'IK'}                 # the two movabs whose 8-byte field run_sudo.c patches: two bytes before the places in sudo-fixedj.sites.tsv
REG = {'rax', 'rbx', 'rcx', 'rdx', 'rsi', 'rdi', 'rbp', 'rsp'} | {f'r{i}' for i in range(8, 16)}
COND = {'b': 'cf', 'ae': '!cf', 'ne': '!zf', 'e': 'zf', 'o': 'of', 'le': '(zf || sf != of)'}
FRAME = r'''
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/mman.h>
typedef uint64_t u64; typedef int64_t i64;
#define M(a) (*(u64 *)(a))
#define NEED if (!ok) { fprintf(stderr, "a flag read after a shift\n"); exit(8); }
#define BASE 0x200000000000ull
#define PAT 0xa5a5a5a5a5a5a5a5ull
static i64 fdiv(i64 x, int s) { __int128 d = (__int128)1 << s, q = x / d; if (x % d && x < 0) q--; return (i64)q; }
static u64 ISIZE, IK, n, out13, outsp;
static void call(u64 rsp, u64 rbx, u64 r12, u64 r14) {
  u64 rax = 3, rcx = PAT, rdx = PAT, rsi = 5, rdi = 6, rbp = 7, r8 = 8, r9 = 9, r10 = 10, r11 = 11, r13 = PAT, r15 = 15, pc;
  int cf = 0, zf = 0, sf = 0, of = 0, ok = 0; n = 0;
  goto L0;
ret:
  if (pc == 0x500000) { out13 = r13; outsp = rsp; return; }
  switch (pc - BASE) {
@CASES@
  default: fprintf(stderr, "ret to %llx\n", (unsigned long long)pc); exit(8);
  }
@BODY@
  fprintf(stderr, "ran off the end\n"); exit(8);
}
static u64 at(u64 a, size_t k) {
  void *p = mmap((void *)a, k, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON, -1, 0);
  if (p != (void *)a) { fprintf(stderr, "address %llx is taken\n", (unsigned long long)a); exit(9); } return a; }
static u64 used(u64 a) { for (int i = 0; i < 1 << 17; i++) if (M(a + 8 * i) != PAT) return (1 << 20) - 8 * i; return 0; }
int main(int c, char **v) {
  u64 env = at(0x200100000000ull, 1 << 20), stk = at(0x200110000000ull, 1 << 20), buf = at(0x200120000000ull, 0x4000), cb = at(0x200130000000ull, 0x4000);
  u64 A = at(0x200200000000ull, 0x4000), U = at(0x200300000000ull, 0x4000), h[3], e0 = env + (1 << 20) - 32, s0 = stk + (1 << 20) - 8;
  static u64 a0[2048], u0[2048]; FILE *f = fopen(v[1], "rb"); if (!f) return 9;
  while (fread(h, 8, 3, f) == 3) {
    unsigned char in[512]; if (h[2] > 512 || h[0] > 512 || fread(in, 1, h[2], f) != h[2]) return 9;
    for (int i = 0; i < 1 << 17; i++) M(env + 8 * i) = M(stk + 8 * i) = PAT;
    for (int i = 0; i < 2048; i++) {
      int j = i - 512; M(buf + 8 * i) = M(cb + 8 * i) = PAT;
      M(A + 8 * i) = a0[i] = j < 0 ? PAT : j < (int)h[2] ? in[j] : 0; M(U + 8 * i) = u0[i] = j >= 0 && j < (int)h[0] ? 0 : PAT;
    }
    M(cb + 16) = env; M(cb + 24) = stk; M(e0) = A + 4096; M(e0 + 8) = h[2]; M(e0 + 16) = U + 4096; M(e0 + 24) = h[0]; M(s0) = 0x500000;
    ISIZE = h[0]; IK = h[1]; call(s0, cb, e0, buf);
    if (M(cb) > 3 || outsp != s0 + 8) return 9;
    printf("%s\t%lld\t%lld\t%lld\t%llu\t%llu\t", (const char *[]){"DONE", "FAULT", "OVF", "RES"}[M(cb)], (long long)out13, (long long)M(buf), (long long)M(buf + 8),
           (unsigned long long)used(env), (unsigned long long)used(stk));
    int any = 0;
    for (int i = 0; i < 2048; i++) {
      if (M(A + 8 * i) != a0[i]) printf("%sa%d:%lld", any++ ? "," : "", i - 512, (long long)M(A + 8 * i));
      if (M(U + 8 * i) != u0[i]) printf("%su%d:%lld", any++ ? "," : "", i - 512, (long long)M(U + 8 * i));
    }
    printf("%s\t%llu\n", any ? "" : "-", (unsigned long long)n);
  }
  return 0;
}
'''


def refuse(why):
    sys.exit(f'steps_sudo_llvm: no rule for {why}')


def isnum(s):
    return re.fullmatch(r'-?0x[0-9a-f]+', s) is not None


def mem(s):
    out = ''
    for sign, t in re.findall(r'([+-]?)([^+-]+)', s[1:-1].replace(' ', '')):
        if t in REG:
            v = t
        elif t[:2] == '8*' and t[2:] in REG:
            v = f'8*{t[2:]}'
        elif isnum(t):
            v = f'{int(t, 16)}ULL'
        else:
            refuse(f'the address {s}')
        out += (sign or '+') + v
    return f'((u64)0{out})'


def val(s):
    if s in REG:
        return s
    if isnum(s):
        return f'(u64)({int(s, 16)}LL)'
    if s.startswith('qword ptr ['):
        return f'M({mem(s[10:])})'
    refuse(f'the operand {s}')


def listing():
    open(f'{work}/llvm.s', 'w').write(f'.text\n.incbin "{IMG}.P.bin"\n')
    subprocess.run(['cc', '-arch', 'x86_64', '-c', f'{work}/llvm.s', '-o', f'{work}/llvm.o'], check=True)
    t = subprocess.run(['objdump', '-d', '--no-show-raw-insn', '--x86-asm-syntax=intel', f'{work}/llvm.o'], capture_output=True, text=True, check=True).stdout
    out = [(int(a, 16), m, re.sub(r'\s*<.*?>', '', o).strip()) for a, m, o in re.findall(r'^\s+([0-9a-f]+):\s+(\S+)[ \t]*(.*)$', t, re.M)]
    size = os.path.getsize(f'{IMG}.P.bin')
    if not out or out[0][0] != 0 or out[-1][0] >= size or any(a[0] >= b[0] for a, b in zip(out, out[1:])):
        refuse('this listing')
    return out


def program(ins, short=0):
    """the C text; short: how many places each shl falls short (the control)"""
    nxt = {a[0]: b[0] for a, b in zip(ins, ins[1:])}
    after = sorted(nxt[a] for a, m, _ in ins if m == 'call')
    goal = {int(o, 16) for _, m, o in ins if m[0] == 'j' or m == 'call'}
    if not goal | set(after) <= {a for a, *_ in ins}:
        refuse('a jump into the middle of an instruction')
    C = []
    for a, m, o in ins:
        p = [x.strip() for x in o.split(',')] if o else []
        if m in ('mov', 'movabs'):
            t = f'{val(p[0])} = {FIELD[a] if a in FIELD else val(p[1])};'
        elif m == 'lea':
            t = f'{val(p[0])} = {mem(p[1])};'
        elif m == 'push':
            t = f'{{ u64 v = {val(p[0])}; rsp -= 8; M(rsp) = v; }}'
        elif m == 'pop':
            t = f'{{ u64 v = M(rsp); rsp += 8; {val(p[0])} = v; }}'
        elif m == 'call':
            t = f'rsp -= 8; M(rsp) = BASE + {nxt[a]}; goto L{int(o, 16)};'
        elif m == 'ret':
            t = 'pc = M(rsp); rsp += 8; goto ret;'
        elif m == 'jmp':
            t = f'goto L{int(o, 16)};'
        elif m[0] == 'j' and m[1:] in COND:
            t = f'NEED; if ({COND[m[1:]]}) goto L{int(o, 16)};'
        elif m[:3] == 'set' and m[3:] in COND and p == ['dl']:
            t = f'NEED; rdx = (rdx & ~(u64)255) | ({COND[m[3:]]} ? 1 : 0);'
        elif m in ('add', 'sub', 'cmp', 'and'):
            x, y = val(p[0]), val(p[1])
            op = 'add' if m == 'add' else 'sub'
            f = 'r = x & y; cf = of = 0;' if m == 'and' else (f'cf = __builtin_{op}_overflow(x, y, &r); {{ i64 q; of = __builtin_{op}_overflow((i64)x, (i64)y, &q); }}')
            t = f'{{ u64 x = {x}, y = {y}, r; {f} zf = !r; sf = (i64)r < 0; ok = 1; {"" if m == "cmp" else x + " = r;"} }}'
        elif m == 'shl' and 0 < int(p[1], 16) < 64:                                              # a product
            t = f'{val(p[0])} *= (u64)1 << {int(p[1], 16) - short}; ok = 0;'
        elif m == 'sar' and 0 < int(p[1], 16) < 64:                                              # a quotient, rounded down
            t = f'{val(p[0])} = fdiv((i64){val(p[0])}, {int(p[1], 16)}); ok = 0;'
        else:
            refuse(f'{m} {o} at {a:#x}')
        C.append((f'L{a}: ' if a == 0 or a in goal or a in after else '') + 'n++; ' + t)
    return FRAME.replace('@CASES@', '\n'.join(f'  case {x}: goto L{x};' for x in after)).replace('@BODY@', '\n'.join(C))


def build(name, text):
    open(f'{work}/{name}.c', 'w').write(text)
    subprocess.run(['cc', '-O0', '-w', f'{work}/{name}.c', '-o', f'{work}/{name}'], check=True)      # -O1 takes many minutes on one function of 60,757 statements


def run(a):
    r = subprocess.run(a, capture_output=True, text=True)
    if r.returncode:
        sys.exit(f'{os.path.basename(a[0])}: exit {r.returncode}, {r.stderr[:200]}')
    return [x.split('\t') for x in r.stdout.splitlines()]


ins = listing()
rows = [l.split('\t') for l in open(f'{here}/S4-SUDO-STEPS.tsv', encoding='utf-8').read().split('\n')[1:] if l]
J = [f'{work}/steps_sudo-sudo-fixedj.P.bin-{i}.jobs' for i in range(4)]
with ThreadPoolExecutor(4) as pool:
    list(pool.map(build, ('llvm', 'llvm-short'), (program(ins), program(ins, 1))))
    mine = list(pool.map(lambda j: run([f'{work}/llvm', j]), J))
    cpu = list(pool.map(lambda j: run([f'{work}/run_sudo', f'{IMG}.P.bin', f'{IMG}.sites.tsv', j]), J))
    bad = list(pool.map(lambda j: run([f'{work}/llvm-short', j]), J))
whole = all(len(x) == len(rows[i::4]) for y in (mine, cpu, bad) for i, x in enumerate(y))
rec = sum(a[:7] == b for x, y in zip(mine, cpu) for a, b in zip(x, y))
cnt = sum(a[7] == t[6] for i, x in enumerate(mine) for a, t in zip(x, rows[i::4]))
r2 = sum(a[:7] != b[:7] for x, y in zip(bad, mine) for a, b in zip(x, y))
c2 = sum(a[7] != b[7] for x, y in zip(bad, mine) for a, b in zip(x, y))
print(f'{len(ins)} instructions; inputs {len(rows)}: the processor\'s record on {rec}, the table\'s count on {cnt}')
print(f'control, every shl one place short: {r2} records and {c2} counts differ')
ok = whole and rec == cnt == len(rows) > 0 and r2 > 0 and c2 > 0
print('STEPS-SUDO-LLVM-END', 'ok' if ok else 'NOT ok')
sys.exit(not ok)
