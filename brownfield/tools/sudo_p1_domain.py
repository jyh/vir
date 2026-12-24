#!/usr/bin/env python3
"""sudo_p1_domain.py: row 1059 (PREDICTIONS-SUDO-P1-DOMAIN): on which inputs does the loop of CVE-2021-3156 (sudo 1.9.5p1, object-SUDO/unescape_packed.c) go wrong, exactly? No Lean is run.

usage: python3 -I -B tools/sudo_p1_domain.py OUTDIR      (any cwd; OUTDIR must not exist: the binary and the cases)   about a minute, six processes

The spec is one pass over the cells of `from`, `p1out` below. It is compared with
  the MODEL   tools/sudo_item5.py `model`: the C's loop with bounds, which row 704 found equal to the native C and to T's interpreter on 60,605 cases;
  the C       object-SUDO/unescape_packed.c at -O0, not sanitised: each of the two buffers ends at a page that cannot be touched, so the first access behind one of them is caught, and where it was;
  T's TERM    T's interpreter on T's --movechk term, with the block that the run is in when it faults.
Populations: A and B of row 704; C: k arguments asked for, one or two whole arguments more behind them, at sizes around the length of the right text and of p1's.
LIMITS: arguments of at most 3 bytes over 9 byte values; -O0 and one compiler; an access before a buffer is not caught by the guard pages (it needs k = 0, which is in none of the three populations).
"""
import importlib.util
import inspect
import os
import subprocess
import sys
from collections import Counter
from multiprocessing import Pool

sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
OBJ = os.path.join(os.path.dirname(HERE), 'object-SUDO')
sys.path.insert(0, HERE)
import sudo_item5 as I5      # noqa: E402
N = I5.N
FILL = I5.FILL
SPACE = 32

DRIVER = r'''#include <setjmp.h>
#include <signal.h>
#include <stdio.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>
char *unescape_packed(char *user_args, size_t size, char *from, size_t k);
static sigjmp_buf env; static char *volatile bad;
static void on(int s, siginfo_t *i, void *u) { (void)s; (void)u; bad = i->si_addr; siglongjmp(env, 1); }
static int hv(int c) { return c >= '0' && c <= '9' ? c - '0' : c >= 'a' && c <= 'f' ? c - 'a' + 10 : -1; }
static char *page(long P) {   /* one page that can be used and one behind it that cannot */
  char *p = mmap(0, 2 * P, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON, -1, 0);
  if (p == MAP_FAILED || mprotect(p + P, P, PROT_NONE)) _exit(4);
  return p + P;
}
int main(void) {
  long P = sysconf(_SC_PAGESIZE);
  char *fe = page(P), *ue = page(P);
  struct sigaction a; memset(&a, 0, sizeof a); a.sa_sigaction = on; a.sa_flags = SA_SIGINFO;
  sigaction(SIGSEGV, &a, 0); sigaction(SIGBUS, &a, 0);
  static char line[8192];
  while (fgets(line, sizeof line, stdin)) {
    size_t k, size; char hex[4096] = "";
    if (sscanf(line, "%zu %zu %4095s", &k, &size, hex) < 2) return 3;
    size_t lf = strlen(hex) / 2;
    char *from = fe - lf, *ua = ue - size;
    for (size_t j = 0; j < lf; j++) from[j] = (char)(hv(hex[2 * j]) * 16 + hv(hex[2 * j + 1]));
    memset(ua, 0xAA, size);
    if (sigsetjmp(env, 1) == 0) {
      char *r = unescape_packed(ua, size, from, k);
      printf("%s ", r == ua ? "UA" : "OTHER");
      for (size_t j = 0; j < size; j++) printf("%02x", (unsigned char)ua[j]);
      printf("\n");
    } else if (bad >= fe && bad < fe + P) printf("FAULT from %ld\n", (long)(bad - from));
    else if (bad >= ue && bad < ue + P) printf("FAULT user_args %ld\n", (long)(bad - ua));
    else printf("FAULT ? 0\n");
  }
  return 0;
}
'''


def p1out(k, l, esc='copy'):
    """the text that p1 writes with k arguments to read and the cells l left; None where it reads behind them. esc: what an escaped NUL does ('copy' is p1; the others are wrong specs)"""
    out, i, n = [], 0, len(l)
    while k:
        if i >= n:
            return None
        b = l[i]
        if b == 0:
            out.append(SPACE)
            k, i = k - 1, i + 1
        elif b == 92:
            if i + 1 >= n:
                return None
            c = l[i + 1]
            if N.isSp(c):
                out.append(92)
                i += 1
            elif c == 0 and esc == 'end':
                out += [0, SPACE]
                k, i = k - 1, i + 2
            elif c == 0 and esc == 'drop':
                i += 2
            else:
                out.append(c)
                i += 2
        else:
            out.append(b)
            i += 1
    return out


def said(S, D, strict=False):
    """what the claim says of the run: None for a fault, or user_args at its end"""
    if S is None or not 1 <= len(S) <= D or (strict and len(S) == D):
        return None
    return S[:-1] + [0] + [FILL] * (D - len(S))


def population_c(A):
    seen, C = set(), []
    for K, _, fb in A:
        for k in range(1, K):
            if (k, tuple(fb)) in seen:
                continue
            seen.add((k, tuple(fb)))
            S, S1 = N.joinS(fb, k), p1out(k, fb)
            ds = {len(S) - 1, len(S), len(S) + 1} | ({len(S1) - 1, len(S1), len(S1) + 1} if S1 is not None else {len(S) + 4})
            C += [(k, D, fb) for D in sorted(ds) if D >= 0]
    return C


def native(outdir, name, pop):
    exe = os.path.join(outdir, 'p1')
    if not os.path.exists(exe):
        drv = os.path.join(outdir, 'driver.c')
        with open(drv, 'x', encoding='utf-8') as f:
            f.write(DRIVER)
        subprocess.run(['clang', '-O0', '-o', exe, drv, os.path.join(OBJ, 'unescape_packed.c')], check=True, capture_output=True)
    r = subprocess.run([exe], input=''.join('%d %d %s\n' % (k, D, bytes(fb).hex()) for k, D, fb in pop), capture_output=True, text=True, check=True)
    out = []
    for ln in r.stdout.split('\n')[:-1]:
        w = ln.split(' ')
        out.append(('FAULT', {'from': 'READ', 'user_args': 'WRITE'}.get(w[1], '?'), w[1], int(w[2])) if w[0] == 'FAULT' else (w[0], list(bytes.fromhex(w[1]))))
    print('native %s: %d lines for %d cases' % (name, len(out), len(pop)))
    return out


def init():
    """T's interpreter with a hook at each application: the block it enters"""
    global NS, PROG, AT
    T = I5.load_T()
    PROG = T.translate(open(os.path.join(OBJ, 'unescape_packed.O0.ll'), encoding='utf-8').read(), poison=False, layer=True, nodefault=True, movechk=True)[0]
    src, a = inspect.getsource(T.interp), "            names = f[2]\n"
    assert src.count(a) == 1
    AT = [None]

    def hook(x):
        AT[0] = x[1][1]
    NS = dict(T.__dict__, HOOK=hook)
    exec(src.replace(a, "            HOOK(x)\n" + a), NS)


def term(case):
    """(what the run ends in, and where): the cells, or (block, 'load index fault p=.. i=..')"""
    k, D, fb = case
    if D == 0:
        return None
    n = len(fb)
    H = dict(enumerate(fb))
    H.update({n + j: FILL for j in range(D)})
    r = NS['interp'](PROG, {'user_args': ('cap', n), 'size': D, 'from': ('cap', 0), 'k': k}, {'H': H, 'R': {0: n, n: D}})
    if r[0] == 'done':
        return ('UA', [r[3]['H'][n + j] % 256 for j in range(D)])
    return ('FAULT', AT[0], r[1].replace('p=0 ', 'from ').replace('p=%d ' % n, 'user_args ').replace('i=%d' % (n if 'p=0 ' in r[1] else D), 'at its end') if r[0] == 'stuck' else r[0])


def main(argv):
    if len(argv) != 2:
        print(__doc__)
        return 2
    outdir = argv[1]
    os.makedirs(outdir)
    pops = I5.populations()
    pops.append(('C', population_c(pops[0][1])))
    ok, reds = True, Counter()
    with Pool(6, init) as pool:
        for name, pop in pops:
            mo = [I5.model(fb, k, D, False) for k, D, fb in pop]
            sp = [p1out(k, fb) for k, _, fb in pop]
            right = [N.joinS(fb, k) for k, _, fb in pop]
            bug = [any(I5.hitsBug(a) for a in I5.args_of(fb, k)) for k, _, fb in pop]
            want = [None if m[0] == 'FAULT' else m[1] for m in mo]
            bad = sum(said(s, D) != w for s, (_, D, _), w in zip(sp, pop, want))
            print('%s: %d cases, %d hit the bug' % (name, len(pop), sum(bug)))
            print('  SX1 the spec against the model: %d differ' % bad)
            ok &= bad == 0
            if name != 'B':
                nat = native(outdir, name, pop)
                d = sum(a != (m if m[0] == 'FAULT' else ('UA', m[1])) for a, m in zip(nat, mo))
                print('  SX2 the native C against the model: %d differ; faults %s' % (d, dict(Counter('%s %s' % a[1:3] for a in nat if a[0] == 'FAULT'))))
                ok &= d == 0 and len(nat) == len(pop)
            # the table: does it hit the bug, does the right text fit, what p1 does
            tab, eq = Counter(), 0
            for (k, D, _), w, r, b in zip(pop, want, right, bug):
                good = said(r, D)
                res = 'faults' if w is None else 'returns the right text' if w == good else 'returns another text'
                eq += b and w is not None and w == good
                tab[('hits the bug' if b else 'no hit', 'S fits' if len(r) <= D else 'S does not fit', res)] += 1
            for key in sorted(tab):
                print('  %-13s %-15s %-23s %6d' % (key + (tab[key],)))
            print('  SX3, SX4 cases that hit the bug: %d return, and %d of those return the right text' % (sum(b and w is not None for b, w in zip(bug, want)), eq))
            ok &= eq == 0 and (name != 'A' or not any(b and w is not None for b, w in zip(bug, want)))
            tr = pool.map(term, pop, 256)
            d = sum(t is not None and (None if t[0] == 'FAULT' else t[1]) != w for t, w in zip(tr, want))
            doors = Counter(t[1:] for t in tr if t is not None and t[0] == 'FAULT')
            print('  SX5 T\'s term against the model: %d differ; %d not run (D = 0); its faults:' % (d, sum(t is None for t in tr)))
            for key, c in sorted(doors.items()):
                print('      block %2d  %-45s %6d' % (key + (c,)))
            ok &= d == 0
            W = {'W1': [said(p1out(k, fb, 'end'), D) for k, D, fb in pop], 'W2': [said(p1out(k, fb, 'drop'), D) for k, D, fb in pop],
                 'W3': [said(s, D, True) for s, (_, D, _) in zip(sp, pop)], 'W4': [said(r, D) for r, (_, D, _) in zip(right, pop)]}
            red = {w: sum(a != b for a, b in zip(v, want)) for w, v in W.items()}
            print('  SX6 the wrong specs differ on: %s' % red)
            reds.update(red)
    print('SX6 each wrong spec fails somewhere: %s' % dict(reds))
    ok &= all(reds[w] for w in ('W1', 'W2', 'W3', 'W4'))
    print('VERDICT: %s' % ('ALL HOLD' if ok else 'NOT ALL'))
    return 0 if ok else 1


if __name__ == '__main__':
    sys.exit(main(sys.argv))
