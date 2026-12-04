#!/usr/bin/env python3
"""sudo_item5.py — STATUS-vir row 704 (PREDICTIONS-SUDO-ITEM5): fix-packet item 5, "the patch changes nothing for inputs that
never hit the bug", measured for sudo CVE-2021-3156 in its D6 form: p1 = object-SUDO/unescape_packed.c (SUDO_1_9_5p1) against
p2 = object-SUDO/unescape_packed_fixed.c (SUDO_1_9_5p2, the maintainers' fix), on TWO axes:
  native: clang -O0 + AddressSanitizer, from and user_args heap blocks of EXACTLY their sizes, one forked child per case;
  T:      T's reference interpreter (tools/llvm2s1.py interp) on T's --movechk terms of the two frozen -O0 files (row 548's flags).
The MODEL is a transcription of the two C loops over byte lists with bounds (a read or write outside a block is a FAULT);
its p2 is checked against row 552's spec (sudo_d6_native.spec, read from the Lean definitions) on every case it covers.

THE DOMAIN (item 5's "inputs that never hit the bug"), DEFINED here, not typed: hitsBug(arg) scans an argument by unesc's own
recursion and is true iff the scan STANDS on the argument's last byte and that byte is a backslash (p1 then escapes the NUL).
  domain(case) = no argument hitsBug  AND  |S| <= D      (S = joinS, the spec's output; D = size)
Classes, per case, of the pair (p1, p2): EQ both finish, equal · DIFF both finish, differ · FIX p1 faults, p2 finishes ·
BOTH both fault · BREAK p1 finishes, p2 faults.

usage: sudo_item5.py --model [--mutant-fix|--mutant-domain]   the model's counts only (no binary, no T): the pinned prediction
       sudo_item5.py OUTDIR [--mutant-fix]                     both axes; OUTDIR must not exist (scratch: binaries, cases)
--mutant-fix     the pinned red: p2's SECOND room check (before the space) becomes `< 2`, made by a once-only replacement;
                 its -O0 IR made by object-SUDO/CMD.txt's recipe in OUTDIR. It must red the domain claim on BOTH axes.
--mutant-domain  the domain's red, model only: hitsBug is false everywhere.
Populations: A = row 552's (sudo_d6_native.population(), sizes 0, |S|-1, |S|, |S|+1); B = each distinct input of A with the tail
[97, 0] appended to from (more of sudo's contiguous memory, as DI4's V2) at sizes |S| and |S|+4.
T axis: D = 0 is NOT run (a zero-length region is not a WF L2 store: RESULTS-SUMCOPY-SQUARE Addendum 1); T's cells read mod 256.
F1 (a seat card): ASan's malloc(0) here has a readable first byte, so a 0-size block is poisoned in the driver.
Prints names relative to the brownfield dir only. Exit 0 iff every check printed as a verdict holds (a mutant run exits 0 iff
its red FIRES on every axis it names).
"""
import itertools
import os
import re
import resource
import subprocess
import sys
import importlib.util

here = os.path.dirname(os.path.abspath(__file__))
obj = os.path.join(here, '..', 'object-SUDO')
sys.path.insert(0, here)
import sudo_d6_native as N   # noqa: E402  (row 552: ALPHA, isSp, unesc, joinS, spec, population)

FILL = 0xAA
CAP_MB = int(os.environ.get('CAP_MB', '2048'))
TAIL = [97, 0]
OLD2 = '(to - user_args) < 1)'
DRIVER = r'''#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
#include <sys/wait.h>
#include <sanitizer/asan_interface.h>
char *unescape_packed(char *user_args, size_t size, char *from, size_t k);
static int hv(int c) { return c >= '0' && c <= '9' ? c - '0' : c >= 'a' && c <= 'f' ? c - 'a' + 10 : -1; }
int main(void) {
  static char line[8192]; unsigned long i = 0;
  while (fgets(line, sizeof line, stdin) != NULL) {
    size_t k, size; char hex[4096] = "";
    if (sscanf(line, "%zu %zu %4095s", &k, &size, hex) < 2) return 3;
    size_t hl = strlen(hex), lf = hl / 2;
    if (hl % 2) return 3;
    printf("C %lu\n", i); fflush(stdout);
    pid_t p = fork();
    if (p < 0) return 4;
    if (p == 0) {
      dup2(1, 2);
      char *from = malloc(lf), *ua = malloc(size);
      for (size_t j = 0; j < lf; j++) from[j] = (char)(hv(hex[2 * j]) * 16 + hv(hex[2 * j + 1]));
      memset(ua, 0xAA, size);
      if (lf == 0) ASAN_POISON_MEMORY_REGION(from, 1);   /* F1 */
      if (size == 0) ASAN_POISON_MEMORY_REGION(ua, 1);   /* F1 */
      printf("RANGES from=%p+%zu user_args=%p+%zu\n", (void *)from, lf, (void *)ua, size); fflush(stdout);
      char *r = unescape_packed(ua, size, from, k);
      printf("R %s", r == NULL ? "NULL" : r == ua ? "UA" : "OTHER");
      if (size == 0) printf(" -");
      else { printf(" "); for (size_t j = 0; j < size; j++) printf("%02x", (unsigned char)ua[j]); }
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


def hitsBug(bs, mutant=False):
    """unesc's recursion (sudo_d6_native.unesc), with one added clause: standing on the last byte, a backslash."""
    if mutant:
        return False
    i = 0
    while i < len(bs):
        if i + 1 < len(bs) and bs[i] == 92 and not N.isSp(bs[i + 1]):
            i += 2
        elif i + 1 == len(bs) and bs[i] == 92:
            return True
        else:
            i += 1
    return False


def args_of(fb, k):
    zs = [j for j, b in enumerate(fb) if b == 0][:k]
    out, o = [], 0
    for z in zs:
        out.append(fb[o:z])
        o = z + 1
    return out


class Fault(Exception):
    pass


def model(fb, k, D, fix, mutfix=False):
    """The C loop of p1 (fix=False) or p2 (fix=True) over from = fb and a user_args of D cells pre-filled with FILL.
    Returns ('UA'|'NULL', cells) or ('FAULT', 'READ'|'WRITE', 'from'|'user_args', offset) at the FIRST bad access."""
    ua, f, t = [FILL] * D, 0, 0

    def rd(i):
        if not 0 <= i < len(fb):
            raise Fault(('FAULT', 'READ', 'from', i))
        return fb[i]

    def wr(j, v):
        if not 0 <= j < D:
            raise Fault(('FAULT', 'WRITE', 'user_args', j))
        ua[j] = v
    try:
        while k != 0:
            while rd(f) != 0:
                if fix:
                    if rd(f) == 92 and rd(f + 1) != 0 and not N.isSp(rd(f + 1)):
                        f += 1
                    if D - t < 1:
                        return ('NULL', ua)
                elif rd(f) == 92 and not N.isSp(rd(f + 1)):
                    f += 1
                v = rd(f)
                wr(t, v)
                t, f = t + 1, f + 1
            if fix and D - t < (2 if mutfix else 1):
                return ('NULL', ua)
            wr(t, 32)
            t, k, f = t + 1, k - 1, f + 1
        t -= 1
        wr(t, 0)
        return ('UA', ua)
    except Fault as e:
        return e.args[0]


def klass(o1, o2):
    f1, f2 = o1[0] == 'FAULT', o2[0] == 'FAULT'
    if f1 and f2:
        return 'BOTH'
    if f1:
        return 'FIX'
    if f2:
        return 'BREAK'
    return 'EQ' if o1 == o2 else 'DIFF'


def populations():
    A, _, _, _ = N.population()
    seen, B = set(), []
    for k, D, fb in A:
        if (k, tuple(fb)) in seen:
            continue
        seen.add((k, tuple(fb)))
        L = len(N.joinS(fb, k))
        for D2 in (L, L + 4):
            B.append((k, D2, list(fb) + TAIL))
        check_rss()
    return [('A', A), ('B', B)]


def in_domain(fb, k, D, mutdom=False):
    return not any(hitsBug(a, mutdom) for a in args_of(fb, k)) and len(N.joinS(fb, k)) <= D


def tally(pop, outs, mutdom=False):
    """outs[i] = (o1, o2) for pop[i] (None = not run). Returns a dict of counts."""
    c = {}
    for (k, D, fb), oo in zip(pop, outs):
        if oo is None:
            continue
        key = ('IN' if in_domain(fb, k, D, mutdom) else 'OUT', klass(*oo))
        c[key] = c.get(key, 0) + 1
        hb = any(hitsBug(a) for a in args_of(fb, k))
        if key == ('OUT', 'DIFF'):
            c['DIFF-hitsBug'] = c.get('DIFF-hitsBug', 0) + (1 if hb else 0)
        if key[0] == 'OUT' and hb:
            c['OUT-hitsBug'] = c.get('OUT-hitsBug', 0) + 1
    return c


def show(tag, c):
    keys = sorted(k for k in c if isinstance(k, tuple))
    print('  %s: %s' % (tag, ', '.join('%s/%s %d' % (a, b, c[(a, b)]) for a, b in keys)))
    print('  %s: OUT with a hitsBug argument %d; OUT/DIFF with a hitsBug argument %d' %
          (tag, c.get('OUT-hitsBug', 0), c.get('DIFF-hitsBug', 0)))


def in_bad(c):
    return sum(v for k, v in c.items() if isinstance(k, tuple) and k[0] == 'IN' and k[1] != 'EQ')


def model_outs(pop, mutfix):
    return [(model(fb, k, D, False), model(fb, k, D, True, mutfix)) for k, D, fb in pop]


def build(outdir, name, src):
    exe = os.path.join(outdir, name)
    drv = os.path.join(outdir, 'driver.c')
    if not os.path.exists(drv):
        with open(drv, 'x') as fh:
            fh.write(DRIVER)
    r = subprocess.run(['clang', '-fsanitize=address', '-O0', '-g', '-o', exe, drv, src], capture_output=True, text=True)
    print('build %s: rc=%d, %d warning line(s)' % (name, r.returncode, r.stderr.count('warning:')))
    return exe if r.returncode == 0 else None


def native(exe, pop, outdir, name):
    cf = os.path.join(outdir, 'cases-%s.txt' % name)
    with open(cf, 'x') as fh:
        fh.writelines('%d %d %s\n' % (k, D, ''.join('%02x' % b for b in fb)) for k, D, fb in pop)
    with open(cf) as fin:
        r = subprocess.run([exe], stdin=fin, capture_output=True, text=True,
                           env=dict(os.environ, ASAN_OPTIONS='detect_leaks=0:symbolize=0:abort_on_error=0'))   # A1, A2: no atos, no abort
    check_rss()
    blocks = re.split(r'^C (\d+)\n', r.stdout, flags=re.M)[1:]
    res = {}
    for idx, body in zip(blocks[0::2], blocks[1::2]):
        i = int(idx)
        k, D, fb = pop[i]
        rm = re.search(r'^RANGES from=(0x[0-9a-f]+)\+(\d+) user_args=(0x[0-9a-f]+)\+(\d+)$', body, re.M)
        am = re.search(r'^(READ|WRITE) of size \d+ at (0x[0-9a-f]+)', body, re.M)
        gm = re.search(r'^R (UA|NULL|OTHER) (\S+)$', body, re.M)
        if am and rm:
            a, out = int(am.group(2), 16), ('FAULT', am.group(1), '?', -1)
            for nm, s, n in (('from', rm.group(1), rm.group(2)), ('user_args', rm.group(3), rm.group(4))):
                if int(s, 16) <= a <= int(s, 16) + int(n):
                    out = ('FAULT', am.group(1), nm, a - int(s, 16))
            res[i] = out
        elif gm and not re.search(r'AddressSanitizer', body):
            h = gm.group(2)
            res[i] = (gm.group(1), [] if h == '-' else [int(h[2 * j:2 * j + 2], 16) for j in range(len(h) // 2)])
        else:
            res[i] = ('UNCLASSIFIED',)
    print('native %s: rc=%d, %d case block(s) of %d, %d ASan report(s)' %
          (name, r.returncode, len(res), len(pop), r.stdout.count('ERROR: AddressSanitizer')))
    return [res.get(i, ('MISSING',)) for i in range(len(pop))]


def load_T():
    spec = importlib.util.spec_from_file_location('T', os.path.join(here, 'llvm2s1.py'))
    T = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(T)
    return T


def t_axis(T, llpath, pop):
    prog = T.translate(open(llpath).read(), poison=False, layer=True, nodefault=True, movechk=True)[0]
    out = []
    for n, (k, D, fb) in enumerate(pop):
        if D == 0:
            out.append(None)
            continue
        lf = len(fb)
        H = {j: fb[j] for j in range(lf)}
        H.update({lf + j: FILL for j in range(D)})
        r = T.interp(prog, {'user_args': ('cap', lf), 'size': D, 'from': ('cap', 0), 'k': k}, {'H': H, 'R': {0: lf, lf: D}})
        if r[0] == 'done':
            v = r[1]
            kind = 'UA' if v == ('pair', ('bool', True), ('int', 0)) else 'NULL' if v[0] == 'pair' and v[1] == ('bool', False) \
                else 'OTHER:%r' % (v,)
            out.append((kind, [r[3]['H'][lf + j] % 256 for j in range(D)]))
        elif r[0] == 'stuck':
            out.append(('FAULT', r[1]))
        else:
            out.append(('T-%s' % r[0],))
        if n % 5000 == 0:
            check_rss()
    return out


def agree(model_o, axis_o, exact):
    """exact: the native axis (fault kind, region and offset must match); else T (a fault is a fault)."""
    if axis_o is None:
        return None
    if model_o[0] == 'FAULT' or axis_o[0] == 'FAULT':
        return model_o == axis_o if exact else (model_o[0] == axis_o[0] == 'FAULT')
    return model_o == axis_o


def main(argv):
    mutfix, mutdom = '--mutant-fix' in argv, '--mutant-domain' in argv
    rest = [a for a in argv[1:] if not a.startswith('--mutant-')]
    pops = populations()
    bad = 0
    print('populations: %s' % ', '.join('%s N=%d' % (nm, len(p)) for nm, p in pops))
    for nm, p in pops:
        mo = model_outs(p, mutfix)
        if nm == 'A':
            mism = sum(1 for (k, D, fb), (o1, o2) in zip(p, mo) if not mutfix and o2 != N.spec(fb, k, D))
            print('model p2 = row 552 spec on A: %d mismatch(es) of %d' % (mism, len(p)))
            bad += mism
        c = tally(p, mo, mutdom)
        print('MODEL %s%s:' % (nm, ' (mutant-fix)' if mutfix else ' (mutant-domain)' if mutdom else ''))
        show('model', c)
        print('  model IN-domain cases not EQ: %d' % in_bad(c))
        p2f = sum(1 for o in mo if o[1][0] == 'FAULT')
        print('  model p2 faults: %d' % p2f)
        bad += p2f
        if not (mutfix or mutdom):
            bad += in_bad(c)
        else:
            fired = in_bad(c) > 0
            print('  RED %s: %s' % (nm, 'FIRES' if fired else 'DOES NOT FIRE'))
            if not fired and (nm == 'A' or mutfix):
                bad += 1
    if rest[:1] == ['--model'] or not rest:
        print('VERDICT (model only): %s' % ('ALL HOLD' if bad == 0 else '%d FAILURE(S)' % bad))
        return 0 if bad == 0 else 1
    outdir = rest[0]
    os.makedirs(outdir)
    p1 = build(outdir, 'p1', os.path.join(obj, 'unescape_packed.c'))
    p2src, p2ll = os.path.join(obj, 'unescape_packed_fixed.c'), os.path.join(obj, 'unescape_packed_fixed.O0.ll')
    if mutfix:
        s = open(p2src).read()
        if s.count(OLD2) != 2:
            print('mutant-fix: expected 2 occurrences of the room test, found %d' % s.count(OLD2))
            return 1
        a, _, b = s.rpartition(OLD2)
        p2src = os.path.join(outdir, 'unescape_packed_mut.c')
        with open(p2src, 'x') as fh:
            fh.write(a + OLD2.replace('< 1', '< 2') + b)
        p2ll = os.path.join(outdir, 'unescape_packed_mut.O0.ll')
        r = subprocess.run(['clang', '-O0', '-g', '-S', '-emit-llvm', '-fno-discard-value-names', '-Xclang', '-disable-O0-optnone',
                            '-fdebug-prefix-map=%s=.' % outdir, '-o', p2ll, p2src], capture_output=True, text=True)
        print('mutant-fix IR: rc=%d' % r.returncode)
    p2 = build(outdir, 'p2', p2src)
    if not (p1 and p2):
        return 1
    T = load_T()
    for nm, p in pops:
        mo = model_outs(p, mutfix)
        nat = list(zip(native(p1, p, outdir, nm + '-p1'), native(p2, p, outdir, nm + '-p2')))
        tt = list(zip(t_axis(T, os.path.join(obj, 'unescape_packed.O0.ll'), p), t_axis(T, p2ll, p)))
        tt = [None if a is None else (a, b) for a, b in tt]
        for ax, outs, exact in (('NATIVE', nat, True), ('T', tt, False)):
            c = tally(p, outs)
            print('%s %s:' % (ax, nm))
            show(ax.lower(), c)
            dis = [i for i in range(len(p)) if outs[i] is not None and
                   not (agree(mo[i][0], outs[i][0], exact) and agree(mo[i][1], outs[i][1], exact))]
            run = sum(1 for o in outs if o is not None)
            print('  %s cases run %d; disagree with the model: %d' % (ax.lower(), run, len(dis)))
            for i in dis[:3]:
                print('    case %d %r: model %r / %s %r' % (i, p[i], mo[i], ax.lower(), outs[i]))
            ib = in_bad(c)
            print('  %s IN-domain cases not EQ: %d' % (ax.lower(), ib))
            bad += len(dis)
            if mutfix:
                print('  RED %s %s: %s' % (ax, nm, 'FIRES' if ib > 0 else 'DOES NOT FIRE'))
                bad += 0 if ib > 0 else 1
            else:
                bad += ib
        check_rss()
    print('VERDICT: %s' % ('ALL HOLD' if bad == 0 else '%d FAILURE(S)' % bad))
    return 0 if bad == 0 else 1


if __name__ == '__main__':
    sys.exit(main(sys.argv))
