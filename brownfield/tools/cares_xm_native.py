#!/usr/bin/env python3
"""cares_xm_native.py — STATUS-vir row 708 step 2 (PREDICTIONS-T-CROSSMOVE XM6-XM7): is T's term for the c-ares WRITER
(object-CARES/cares_encode.O0.ll, accepted once T has its cross-move rule) the same function as the native code? Three axes:
  model:  a transcription of cares_encode.c's loops over byte lists with bounds (a read or write outside a block is a FAULT);
  native: clang -O0 + AddressSanitizer, the name block of EXACTLY len + 1 bytes (its NUL) and the output block of EXACTLY
          `out` bytes, prefilled 0xAA, one forked child per case;
  T:      T's reference interpreter (tools/llvm2s1.py interp) on T's term in each of the 8 LAYER modes (poison, nodefault,
          movechk); the 8 non-layer modes reject at the writer's `trunc i32 to i8` (T's first subset has no trunc).
A case is (name bytes, out). Its outcome: ('DONE', return value as a signed int32, the out block's bytes) or
('FAULT', READ|WRITE, region, offset). Population: every name over ALPHA of length 0..LMAX, plus the boundary names of
boundary(); each name at out = len + 2 (p2's room for the writer: strlen + 2, row 709's sizing) and out = len + 1 (one less).
T's cells are read mod 256; a T fault is a fault (`store index fault` is WRITE, `load index fault` is READ, region by address).

usage: cares_xm_native.py --model [--mutant-model]    the model's counts only (no binary, no T): the pinned prediction
       cares_xm_native.py OUTDIR [--mutant-model]     all three axes; OUTDIR must not exist (scratch: binary, cases)
--mutant-model   the agreement check's red: the model's label limit becomes `len > 64` (one more than NS_MAXLABEL 63). Every
                 axis must DISAGREE with it on exactly the cases where it differs from the true model (their number is
                 printed by `--model --mutant-model`), and on no other; the run exits 0 iff every axis does.
Native ASan options as row 704's A1/A2 (feedback: symbolize=0:abort_on_error=0, no atos, no crash reporter).
Prints names relative to the brownfield dir only. Exit 0 iff every verdict printed holds.
"""
import itertools
import os
import re
import resource
import subprocess
import sys
import importlib.util

here = os.path.dirname(os.path.abspath(__file__))
obj = os.path.join(here, '..', 'object-CARES')
ALPHA = [97, 46, 92, 0xae]   # 'a', '.', '\\', a byte >= 128 (the writer's `char` is signed: sext, never equal to '.')
LMAX = 6
FILL = 0xAA
CAP_MB = int(os.environ.get('CAP_MB', '2048'))
NB = 1000   # T's name region base (the out region is at 0)


def boundary():
    a = [97]
    return [a * 63, a * 64, a * 63 + [46, 98], [98, 46] + a * 64, a * 62 + [92, 46], a * 63 + [92, 46],
            a * 63 + [46], [92, 46] * 32, a * 3 + [92], a * 3 + [92, 92]]


def population():
    names = [list(t) for n in range(LMAX + 1) for t in itertools.product(ALPHA, repeat=n)] + boundary()
    return [(nm, len(nm) + d) for nm in names for d in (2, 1)]


def sx8(b):
    return b - 256 if b >= 128 else b


def model(name, out, mut=False):
    """cares_encode.c over byte lists. The name block is name + [0]; reads past it and writes past out FAULT."""
    nb = name + [0]
    q, buf = 0, [FILL] * out

    def rd(i):
        if not 0 <= i < len(nb):
            raise Fault('READ', 'name', i)
        return sx8(nb[i])

    def wr(v):
        nonlocal q
        if not 0 <= q < out:
            raise Fault('WRITE', 'out', q)
        buf[q] = v % 256
        q += 1
    try:
        n = 0
        if rd(n) == 46 and rd(n + 1) == 0:
            n += 1
        while rd(n):
            if rd(n) == 46:
                return ('DONE', -1, buf)
            ln, p = 0, n
            while rd(p) and rd(p) != 46:
                if rd(p) == 92 and rd(p + 1) != 0:
                    p += 1
                ln += 1
                p += 1
            if ln > (64 if mut else 63):
                return ('DONE', -1, buf)
            wr(ln)
            p = n
            while rd(p) and rd(p) != 46:
                if rd(p) == 92 and rd(p + 1) != 0:
                    p += 1
                wr(nb[p])
                p += 1
            if not rd(p):
                break
            n = p + 1
        wr(0)
        return ('DONE', q, buf)
    except Fault as f:
        return ('FAULT',) + f.args


class Fault(Exception):
    pass


DRIVER = r'''#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
#include <sys/wait.h>
int cares_encode(unsigned char *q0, const char *name);
static int hv(int c) { return c >= '0' && c <= '9' ? c - '0' : c >= 'a' && c <= 'f' ? c - 'a' + 10 : -1; }
int main(void) {
  static char line[8192]; unsigned long i = 0;
  while (fgets(line, sizeof line, stdin) != NULL) {
    size_t out; char hex[4096] = "";
    if (sscanf(line, "%zu %4095s", &out, hex) < 1) return 3;
    if (strcmp(hex, "-") == 0) hex[0] = 0;
    size_t hl = strlen(hex), ln = hl / 2;
    if (hl % 2) return 3;
    printf("C %lu\n", i); fflush(stdout);
    pid_t p = fork();
    if (p < 0) return 4;
    if (p == 0) {
      dup2(1, 2);
      char *name = malloc(ln + 1); unsigned char *q0 = malloc(out);
      for (size_t j = 0; j < ln; j++) name[j] = (char)(hv(hex[2 * j]) * 16 + hv(hex[2 * j + 1]));
      name[ln] = 0;
      memset(q0, 0xAA, out);
      printf("RANGES name=%p+%zu out=%p+%zu\n", (void *)name, ln + 1, (void *)q0, out); fflush(stdout);
      int r = cares_encode(q0, name);
      printf("R %d ", r);
      for (size_t j = 0; j < out; j++) printf("%02x", q0[j]);
      printf("\n"); fflush(stdout);
      _exit(0);
    }
    int st; waitpid(p, &st, 0);
    printf("E %lu %d\n", i, WIFEXITED(st) ? WEXITSTATUS(st) : -WTERMSIG(st)); fflush(stdout);
    i++;
  }
  return 0;
}
'''


def check_rss():
    m = max(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss, resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    if m / (1024 * 1024) > CAP_MB:
        print('RSS CAP: %.0f MB > %d MB, exiting' % (m / (1024 * 1024), CAP_MB))
        sys.exit(9)


def build(outdir):
    exe, drv = os.path.join(outdir, 'enc'), os.path.join(outdir, 'driver.c')
    with open(drv, 'x') as fh:
        fh.write(DRIVER)
    r = subprocess.run(['clang', '-fsanitize=address', '-O0', '-g', '-o', exe, drv, os.path.join(obj, 'cares_encode.c')],
                       capture_output=True, text=True)
    print('build enc: rc=%d, %d warning line(s)' % (r.returncode, r.stderr.count('warning:')))
    return exe if r.returncode == 0 else None


def native(exe, pop, outdir):
    cf = os.path.join(outdir, 'cases.txt')
    with open(cf, 'x') as fh:
        fh.writelines('%d %s\n' % (out, ''.join('%02x' % b for b in nm) or '-') for nm, out in pop)
    with open(cf) as fin:
        r = subprocess.run([exe], stdin=fin, capture_output=True, text=True,
                           env=dict(os.environ, ASAN_OPTIONS='detect_leaks=0:symbolize=0:abort_on_error=0'))
    check_rss()
    blocks = re.split(r'^C (\d+)\n', r.stdout, flags=re.M)[1:]
    res = {}
    for idx, body in zip(blocks[0::2], blocks[1::2]):
        i = int(idx)
        rm = re.search(r'^RANGES name=(0x[0-9a-f]+)\+(\d+) out=(0x[0-9a-f]+)\+(\d+)$', body, re.M)
        am = re.search(r'^(READ|WRITE) of size \d+ at (0x[0-9a-f]+)', body, re.M)
        gm = re.search(r'^R (-?\d+) ([0-9a-f]*)$', body, re.M)
        if am and rm:
            a, o = int(am.group(2), 16), ('FAULT', am.group(1), '?', -1)
            for nm, s, n in (('name', rm.group(1), rm.group(2)), ('out', rm.group(3), rm.group(4))):
                if int(s, 16) <= a <= int(s, 16) + int(n):
                    o = ('FAULT', am.group(1), nm, a - int(s, 16))
            res[i] = o
        elif gm and not re.search(r'AddressSanitizer', body):
            h = gm.group(2)
            res[i] = ('DONE', int(gm.group(1)), [int(h[2 * j:2 * j + 2], 16) for j in range(len(h) // 2)])
        else:
            res[i] = ('UNCLASSIFIED',)
    print('native: rc=%d, %d case block(s) of %d, %d ASan report(s)' %
          (r.returncode, len(res), len(pop), r.stdout.count('ERROR: AddressSanitizer')))
    return [res.get(i, ('MISSING',)) for i in range(len(pop))]


def load_T():
    spec = importlib.util.spec_from_file_location('T', os.path.join(here, 'llvm2s1.py'))
    T = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(T)
    return T


def t_axis(T, prog, pop):
    res = []
    for n, (nm, out) in enumerate(pop):
        H = {j: FILL for j in range(out)}
        H.update({NB + j: b for j, b in enumerate(nm + [0])})
        r = T.interp(prog, {'q0': ('cap', 0), 'name': ('cap', NB)}, {'H': H, 'R': {0: out, NB: len(nm) + 1}})
        if r[0] == 'done':
            v = r[1]
            ok = v[0] == 'bits' and v[1] == 32
            res.append(('DONE', T._sx(v[2], 32), [r[3]['H'][j] % 256 for j in range(out)]) if ok else ('T-VALUE', v))
        elif r[0] == 'stuck':
            m = re.search(r'(load|store) index fault p=(\d+) i=(-?\d+)', r[1])
            res.append(('FAULT', 'READ' if m.group(1) == 'load' else 'WRITE', 'out' if m.group(2) == '0' else 'name', int(m.group(3)))
                       if m else ('FAULT', 'T', r[1]))
        else:
            res.append(('T-%s' % r[0],))
        if n % 5000 == 0:
            check_rss()
    return res


def agree(mo, ax, exact):
    """exact: the native axis (fault kind, region and offset must match); T: a fault is a fault of the same kind and region."""
    if mo[0] == 'FAULT' or ax[0] == 'FAULT':
        return mo == ax if exact else (mo[0] == ax[0] == 'FAULT' and mo[1:3] == ax[1:3])
    return mo == ax


def counts(pop, outs):
    c = {}
    for (nm, out), o in zip(pop, outs):
        k = ('%s out=len+%d' % (o[0] if o[0] != 'DONE' else ('DONE-1' if o[1] == -1 else 'DONE'), out - len(nm)))
        c[k] = c.get(k, 0) + 1
    return ', '.join('%s %d' % kv for kv in sorted(c.items()))


def main(argv):
    mut = '--mutant-model' in argv
    rest = [a for a in argv[1:] if not a.startswith('--mutant-')]
    pop = population()
    names = len(pop) // 2
    mo = [model(nm, out) for nm, out in pop]
    mm = [model(nm, out, mut=True) for nm, out in pop] if mut else mo
    dm = [i for i in range(len(pop)) if mm[i] != mo[i]]   # where the mutant model differs: the red must fire on exactly these
    print('population: %d names (%d of length 0..%d over %d letters, %d boundary), %d cases' %
          (names, names - len(boundary()), LMAX, len(ALPHA), len(boundary()), len(pop)))
    print('MODEL: %s' % counts(pop, mo))
    print('MODEL: the writer fills its room exactly (q = out, 0 spare) on %d case(s) at out=len+2' %
          sum(1 for (nm, out), o in zip(pop, mo) if out == len(nm) + 2 and o[0] == 'DONE' and o[1] == out))
    bad = 0
    if mut:
        print('mutant-model: differs from the model on %d case(s)' % len(dm))
    if rest[:1] == ['--model'] or not rest:
        print('VERDICT (model only): %s' % ('ALL HOLD' if bad == 0 else '%d FAILURE(S)' % bad))
        return 0
    outdir = rest[0]
    os.makedirs(outdir)
    exe = build(outdir)
    if not exe:
        return 1
    T = load_T()
    ll = open(os.path.join(obj, 'cares_encode.O0.ll')).read()
    axes = [('NATIVE', native(exe, pop, outdir), True)]
    for poison, nodefault, movechk in itertools.product((False, True), repeat=3):
        prog = T.translate(ll, poison=poison, layer=True, nodefault=nodefault, movechk=movechk)[0]
        axes.append(('T(poison=%d,nodefault=%d,movechk=%d)' % (poison, nodefault, movechk), t_axis(T, prog, pop), False))
    for ax, outs, exact in axes:
        ref = mm if mut else mo
        dis = [i for i in range(len(pop)) if not agree(ref[i], outs[i], exact)]
        print('%s: %s' % (ax, counts(pop, outs)))
        print('  %s disagrees with the %smodel on %d of %d' % (ax, 'MUTANT ' if mut else '', len(dis), len(pop)))
        # ADDED AFTER XM6's first run (RESULTS-T-CROSSMOVE): a READING beside the pinned verdict, which it does not change. A movechk
        # term faults at the increment that leaves [0, R] (its probe, a READ) where native reports the WRITE at the same offset.
        pe = [i for i in dis if ref[i][0] == outs[i][0] == 'FAULT' and ref[i][1] == 'WRITE' and outs[i][1] == 'READ'
              and ref[i][2:] == outs[i][2:]]
        print('  %s: of those, the movechk probe shape (READ where the model WRITEs, same region and offset): %d; other: %d'
              % (ax, len(pe), len(dis) - len(pe)))
        for i in dis[:3]:
            print('    case %d %r out=%d: model %r / %r' % (i, bytes(pop[i][0]), pop[i][1], ref[i], outs[i]))
        if mut:
            fired = bool(dm) and dis == dm
            print('  RED %s: %s' % (ax, 'FIRES on exactly the %d cases the mutant changes' % len(dm) if fired else 'DOES NOT FIRE as pinned'))
            bad += 0 if fired else 1
        else:
            bad += len(dis)
        check_rss()
    print('VERDICT: %s' % ('ALL HOLD' if bad == 0 else '%d FAILURE(S)' % bad))
    return 0 if bad == 0 else 1


if __name__ == '__main__':
    sys.exit(main(sys.argv))
