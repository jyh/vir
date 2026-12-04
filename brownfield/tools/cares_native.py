#!/usr/bin/env python3
"""cares_native.py — STATUS-vir row 708 step 3 (PREDICTIONS-CARES-NATIVE): c-ares CVE-2016-5180 in its narrowed form, the COUNT
against the WRITER. A version is a SIZE function and the one writer (object-CARES/cares_encode.c, identical in both versions up to
`free`, which D2 removed; ERRATUM E1, object-CARES/ERRATA-CARES.md: its `len` is 1.11.0's `int`, 1.12.0's is `size_t`, so p2's
runs here use 1.11.0's writer, equal to 1.12.0's on labels under 2^31 - 1 bytes): p1 = cares_count (1.11.0's count, verbatim),
p2 = cares_size_fixed (1.12.0's strlen + 2). A case is a
name; each version's run allocates the writer's room at its own size of that name and runs the writer in it. Three axes:
  model:  transcriptions of the two size loops, and cares_xm_native.model for the writer (scored against native in row 708
          step 2, XM6);
  native: clang -O0 + AddressSanitizer: the name block of EXACTLY len + 1 bytes, the room of EXACTLY the version's size,
          prefilled 0xAA, the size function and the writer in one forked child per case and version;
  T:      T's reference interpreter on T's layer terms (poison off, nodefault on, movechk on: row 704's flags) of the size
          function's .O0.ll and of cares_encode.O0.ll; the size term's value is the room the writer's term runs in.
Classes, per name, of the pair (p1, p2): EQ both finish, equal · DIFF both finish, differ · FIX p1 faults, p2 finishes ·
BOTH both fault · BREAK p1 finishes, p2 faults. The BUG predicate, DEFINED here from the name alone (not from a run):
  endsEsc(name): the writer's scan of the LAST label consumes a backslash pair whose second byte is the name's last byte, and
  that byte is '.' (c-ares's "name ends with an escaped dot"); p1's count then omits the last label's length byte. A name on
  which the writer returns -1 first (an empty label, or a label over 63 bytes, by its own scan) is OFF the bug: it writes
  nothing more.
usage: cares_native.py --model [--mutant-fix]    the model's counts only: the pinned prediction
       cares_native.py OUTDIR [--mutant-fix]     all three axes; OUTDIR must not exist
--mutant-fix   the red: p2's `n + 2` becomes `n + 1` (made by a once-only replacement in OUTDIR, its IR by CMD.txt's recipe).
Exit 0 iff every verdict printed holds (a mutant run exits 0 iff its red fires on every axis).
"""
import os
import re
import subprocess
import sys

here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, here)
import cares_xm_native as X   # noqa: E402  (ALPHA, LMAX, FILL, boundary, model = the writer, Fault, sx8, check_rss)

obj = X.obj


def names():
    import itertools
    return [list(t) for n in range(X.LMAX + 1) for t in itertools.product(X.ALPHA, repeat=n)] + X.boundary()


def count_p1(name):
    """cares_count.c: len = 1; per byte (an escape pair is one), len++; then +1 unless the name is empty or its LAST byte is '.'."""
    nb = name + [0]
    ln, p = 1, 0
    while nb[p]:
        if X.sx8(nb[p]) == 92 and nb[p + 1] != 0:
            p += 1
        ln += 1
        p += 1
    if nb[0] and X.sx8(nb[p - 1]) != 46:
        ln += 1
    return ln


def size_p2(name, mut=False):
    return len(name) + (1 if mut else 2)


def ends_esc(name):
    """The writer's own scan (labels, escape pairs) reaches the last byte as the SECOND byte of a pair, and it is '.'."""
    nb, n = name + [0], 0
    if nb[0] == 46 and nb[1] == 0:
        n = 1
    while nb[n]:
        if nb[n] == 46:
            return False   # the writer returns -1 here: an empty label
        p, esc_last, ln = n, False, 0
        while nb[p] and nb[p] != 46:
            esc_last = False
            if nb[p] == 92 and nb[p + 1] != 0:
                p += 1
                esc_last = True
            p += 1
            ln += 1
        if ln > 63:
            return False   # the writer returns -1 at this label, before writing it (D6, NS_MAXLABEL)
        if not nb[p]:
            return esc_last and nb[p - 1] == 46
        n = p + 1
    return False


def klass(o1, o2):
    f1, f2 = o1[0] == 'FAULT', o2[0] == 'FAULT'
    return 'BOTH' if f1 and f2 else 'FIX' if f1 else 'BREAK' if f2 else 'EQ' if o1 == o2 else 'DIFF'


def run_model(nm, mut=False):
    """(p1 outcome, p2 outcome); an outcome is the writer's in a room of the version's size, with the size beside it."""
    s1, s2 = count_p1(nm), size_p2(nm, mut)
    o1, o2 = X.model(nm, s1), X.model(nm, s2)
    # EQ compares what the caller sees: the return and the bytes the writer wrote (the rooms differ in size by design)
    w1 = o1 if o1[0] != 'DONE' else ('DONE', o1[1], o1[2][:max(o1[1], 0)])
    w2 = o2 if o2[0] != 'DONE' else ('DONE', o2[1], o2[2][:max(o2[1], 0)])
    return (w1, s1), (w2, s2)


def tally(pop, outs):
    c = {}
    for nm, ((o1, _), (o2, _)) in zip(pop, outs):
        k = (klass(o1, o2), 'bug' if ends_esc(nm) else 'off')
        c[k] = c.get(k, 0) + 1
    return c


def show(tag, c):
    print('  %s: %s' % (tag, ', '.join('%s/%s %d' % (k[0], k[1], v) for k, v in sorted(c.items()))))


DRIVER = r'''#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
#include <sys/wait.h>
int cares_encode(unsigned char *q0, const char *name);
SIZEDECL;
static int hv(int c) { return c >= '0' && c <= '9' ? c - '0' : c >= 'a' && c <= 'f' ? c - 'a' + 10 : -1; }
int main(void) {
  static char line[8192]; unsigned long i = 0;
  while (fgets(line, sizeof line, stdin) != NULL) {
    char hex[4096] = "";
    if (sscanf(line, "%4095s", hex) < 1) return 3;
    if (strcmp(hex, "-") == 0) hex[0] = 0;
    size_t hl = strlen(hex), ln = hl / 2;
    if (hl % 2) return 3;
    printf("C %lu\n", i); fflush(stdout);
    pid_t p = fork();
    if (p < 0) return 4;
    if (p == 0) {
      dup2(1, 2);
      char *name = malloc(ln + 1);
      for (size_t j = 0; j < ln; j++) name[j] = (char)(hv(hex[2 * j]) * 16 + hv(hex[2 * j + 1]));
      name[ln] = 0;
      size_t out = (size_t)SIZEFN(name);
      unsigned char *q0 = malloc(out);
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


def build(outdir, ver, size_src, fn, decl):
    exe, drv = os.path.join(outdir, 'enc_' + ver), os.path.join(outdir, 'driver_%s.c' % ver)
    with open(drv, 'x') as fh:
        fh.write(DRIVER.replace('SIZEDECL', decl).replace('SIZEFN', fn))
    r = subprocess.run(['clang', '-fsanitize=address', '-O0', '-g', '-o', exe, drv, os.path.join(obj, 'cares_encode.c'), size_src],
                       capture_output=True, text=True)
    print('build enc_%s: rc=%d, %d warning line(s)' % (ver, r.returncode, r.stderr.count('warning:')))
    return exe if r.returncode == 0 else None


def native(exe, pop, outdir, ver):
    cf = os.path.join(outdir, 'cases-%s.txt' % ver)
    with open(cf, 'x') as fh:
        fh.writelines('%s\n' % (''.join('%02x' % b for b in nm) or '-') for nm in pop)
    with open(cf) as fin:
        r = subprocess.run([exe], stdin=fin, capture_output=True, text=True,
                           env=dict(os.environ, ASAN_OPTIONS='detect_leaks=0:symbolize=0:abort_on_error=0'))
    X.check_rss()
    blocks = re.split(r'^C (\d+)\n', r.stdout, flags=re.M)[1:]
    res = {}
    for idx, body in zip(blocks[0::2], blocks[1::2]):
        i = int(idx)
        rm = re.search(r'^RANGES name=(0x[0-9a-f]+)\+(\d+) out=(0x[0-9a-f]+)\+(\d+)$', body, re.M)
        am = re.search(r'^(READ|WRITE) of size \d+ at (0x[0-9a-f]+)', body, re.M)
        gm = re.search(r'^R (-?\d+) ([0-9a-f]*)$', body, re.M)
        size = int(rm.group(4)) if rm else -1
        if am and rm:
            a, o = int(am.group(2), 16), ('FAULT', am.group(1), '?', -1)
            for nm, s, n in (('name', rm.group(1), rm.group(2)), ('out', rm.group(3), rm.group(4))):
                if int(s, 16) <= a <= int(s, 16) + int(n):
                    o = ('FAULT', am.group(1), nm, a - int(s, 16))
            res[i] = (o, size)
        elif gm and not re.search(r'AddressSanitizer', body):
            h, v = gm.group(2), int(gm.group(1))
            res[i] = (('DONE', v, [int(h[2 * j:2 * j + 2], 16) for j in range(max(v, 0))]), size)
        else:
            res[i] = (('UNCLASSIFIED',), size)
    print('native %s: rc=%d, %d case block(s) of %d, %d ASan report(s)' %
          (ver, r.returncode, len(res), len(pop), r.stdout.count('ERROR: AddressSanitizer')))
    return [res.get(i, (('MISSING',), -1)) for i in range(len(pop))]


def t_axis(T, size_ll, pop):
    fl = dict(poison=False, layer=True, nodefault=True, movechk=True)
    ps = T.translate(open(size_ll).read(), **fl)[0]
    pw = T.translate(open(os.path.join(obj, 'cares_encode.O0.ll')).read(), **fl)[0]
    res = []
    for n, nm in enumerate(pop):
        Hn = {X.NB + j: b for j, b in enumerate(nm + [0])}
        rs = T.interp(ps, {'name': ('cap', X.NB)}, {'H': dict(Hn), 'R': {X.NB: len(nm) + 1}})
        if rs[0] != 'done' or rs[1][0] != 'bits':
            res.append((('T-SIZE', rs[:2]), -1))
            continue
        size = rs[1][2]   # count is an int32 and size_fixed a size_t: both non-negative here, so the bits are the value
        o = X.t_axis(T, pw, [(nm, size)])[0]
        if o[0] == 'DONE':
            o = ('DONE', o[1], o[2][:max(o[1], 0)])
        res.append((o, size))
        if n % 2000 == 0:
            X.check_rss()
    return res


def probe_early(mo, ax):
    """T's movechk probe (row 536) faults at the INCREMENT that leaves [0, R] (`*q++ = v` with q one before the room's end + 1),
    which is C's undefined pointer arithmetic, so its fault is a READ at the offset where native reports the WRITE (row 708 step 2,
    XM6: 570 such cases on each movechk term). The same case, region and offset; only the kind differs."""
    return mo[0] == ax[0] == 'FAULT' and mo[1:] == ('WRITE',) + ax[2:] and ax[1] == 'READ'


def agree(mo, ax, exact):
    """native (exact): the size, and the outcome to the fault's kind, region and offset. T: the size, and the outcome to the
    fault's region and offset, its kind equal OR the movechk probe's READ (probe_early)."""
    if mo[1] != ax[1]:
        return False
    return X.agree(mo[0], ax[0], True) or (not exact and probe_early(mo[0], ax[0]))


def main(argv):
    mut = '--mutant-fix' in argv
    rest = [a for a in argv[1:] if not a.startswith('--mutant-')]
    pop = names()
    mo = [run_model(nm, mut) for nm in pop]
    print('population: %d names' % len(pop))
    print('names with endsEsc: %d' % sum(1 for nm in pop if ends_esc(nm)))
    c = tally(pop, mo)
    print('MODEL%s:' % (' (mutant-fix)' if mut else ''))
    show('model', c)
    off_bad = sum(v for k, v in c.items() if k[1] == 'off' and k[0] != 'EQ')
    bug_fix = sum(v for k, v in c.items() if k == ('FIX', 'bug'))
    bug_all = sum(v for k, v in c.items() if k[1] == 'bug')
    print('  off the bug, not EQ: %d · on the bug, FIX: %d of %d' % (off_bad, bug_fix, bug_all))
    fx = [(nm, o) for nm, o in zip(pop, mo) if klass(o[0][0], o[1][0]) == 'FIX']
    one = sum(1 for nm, ((o1, s1), (o2, s2)) in fx if o1[1:] == ('WRITE', 'out', s1) and o2[1] == s1 + 1)
    print('  FIX cases whose p1 fault is ONE byte past p1\'s room (a WRITE at offset = its size, and p2 writes size + 1): %d of %d'
          % (one, len(fx)))
    bad = 0 if mut else off_bad + (bug_all - bug_fix)
    if mut:
        fired = sum(v for k, v in c.items() if k[0] == 'BREAK') > 0
        print('  RED: %s' % ('FIRES' if fired else 'DOES NOT FIRE'))
        bad += 0 if fired else 1
    if rest[:1] == ['--model'] or not rest:
        print('VERDICT (model only): %s' % ('ALL HOLD' if bad == 0 else '%d FAILURE(S)' % bad))
        return 0 if bad == 0 else 1
    outdir = rest[0]
    os.makedirs(outdir)
    p2src, p2ll = os.path.join(obj, 'cares_size_fixed.c'), os.path.join(obj, 'cares_size_fixed.O0.ll')
    if mut:
        s = open(p2src).read()
        if s.count('return n + 2;') != 1:
            print('mutant-fix: expected 1 occurrence of `return n + 2;`, found %d' % s.count('return n + 2;'))
            return 1
        p2src = os.path.join(outdir, 'cares_size_fixed.c')   # the same basename, so the IR's names match the original's
        with open(p2src, 'x') as fh:
            fh.write(s.replace('return n + 2;', 'return n + 1;', 1))
        p2ll = os.path.join(outdir, 'cares_size_fixed.O0.ll')
        r = subprocess.run(['clang', '-O0', '-g', '-S', '-emit-llvm', '-fno-discard-value-names', '-Xclang', '-disable-O0-optnone',
                            '-fdebug-prefix-map=%s=.' % outdir, '-o', p2ll, p2src], capture_output=True, text=True)
        print('mutant-fix IR: rc=%d' % r.returncode)
    e1 = build(outdir, 'p1', os.path.join(obj, 'cares_count.c'), 'cares_count', 'int cares_count(const char *name)')
    e2 = build(outdir, 'p2', p2src, 'cares_size_fixed', 'size_t cares_size_fixed(const char *name)')
    if not (e1 and e2):
        return 1
    T = X.load_T()
    for ax, o1s, o2s, exact in (('NATIVE', native(e1, pop, outdir, 'p1'), native(e2, pop, outdir, 'p2'), True),
                                ('T', t_axis(T, os.path.join(obj, 'cares_count.O0.ll'), pop), t_axis(T, p2ll, pop), False)):
        outs = list(zip(o1s, o2s))
        dis = [i for i in range(len(pop)) if not (agree(mo[i][0], outs[i][0], exact) and agree(mo[i][1], outs[i][1], exact))]
        cx = tally(pop, outs)
        print('%s:' % ax)
        show(ax.lower(), cx)
        print('  %s disagrees with the model on %d of %d' % (ax.lower(), len(dis), len(pop)))
        pe = sum(1 for i in range(len(pop)) for v in (0, 1) if probe_early(mo[i][v][0], outs[i][v][0]))
        print('  %s outcomes agreeing as the movechk probe (a READ where native WRITEs, same offset): %d' % (ax.lower(), pe))
        for i in dis[:3]:
            print('    name %r: model %r / %s %r' % (bytes(pop[i]), mo[i], ax.lower(), outs[i]))
        bad += len(dis)
        if mut:
            fired = sum(v for k, v in cx.items() if k[0] == 'BREAK') > 0
            print('  RED %s: %s' % (ax, 'FIRES' if fired else 'DOES NOT FIRE'))
            bad += 0 if fired else 1
        else:
            bad += sum(v for k, v in cx.items() if k[1] == 'off' and k[0] != 'EQ') + \
                sum(v for k, v in cx.items() if k[1] == 'bug' and k[0] != 'FIX')
        X.check_rss()
    print('VERDICT: %s' % ('ALL HOLD' if bad == 0 else '%d FAILURE(S)' % bad))
    return 0 if bad == 0 else 1


if __name__ == '__main__':
    sys.exit(main(sys.argv))
