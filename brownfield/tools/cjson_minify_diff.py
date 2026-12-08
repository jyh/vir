"""cjson_minify_diff.py (STATUS-vir row 888, PREDICTIONS-CJSON-DIFF): T's term for cJSON_Minify v1.7.10 at row 887's two
stand-ins (object-NEXT887/obj/cjson_minify_v1710__S2.O0.ll) against the native ASan table (object-NEXT887/diff888/
cjson.native.txt, written by run_native_888.py), case by case, in every MODE T accepts.

usage (from brownfield/): python3 -I tools/cjson_minify_diff.py T_PATH [--modes] [--ll PATH] [--kw NAME,…]   (rc 0 iff every run agrees)
  --ll, --kw (row 911): another .ll (v1.7.10 itself) and T keywords set in every mode (voidret, boolnot); with neither, row 888's run.
  --modes: translate only (no table read, no interp); print each mode's verdict and the population size. The pin's dry step.
MODES: the 16 of row 887's D16 (poison x layer x nodefault x movechk), then the c-ares/sudo intake's flags without the heap and
tag rules this function has no use for: `layer nodefault capvar` (C) and the same with the hardened set (H: movechk_join,
poison_join, movechk_formed; tools/llvm2s1.py's header, row 733).
The caller's region is cap 0 with R = n = len(input) + 1, its cells the input's bytes and a final 0 (T holds an i8 as 0..255).
A case agrees when:
  native `OK <hex>`  <->  T `done`, return value 0, and cell j of region 0 equals byte j of <hex> for every j < n;
  native `ASAN:… READ at o of a n-byte region`  <->  T `load index fault p=0 i=o`; or, in a movechk mode only, `i = o - 1` with
     o - 1 >= n: the PROBE form (a pointer formed past one-past-the-end is probed at (cap, o - 1) where it is formed, one step
     before native's read at o; row 864's XM6/XM7 reading). Each PROBE agreement is counted and printed apart;
  native `HANG`  <->  T `fuel`.
LIMITS: one function, one region, strings of length <= 4 over a 10-byte alphabet (cases_888.py); T's term is run by T's own
reference interpreter (llvm2s1.interp), not by L1/L2's Lean semantics; the native side is Apple clang -O0 with ASan on this box.
"""
import importlib.util
import itertools
import os
import re
import sys

LL = os.path.join('object-NEXT887', 'obj', 'cjson_minify_v1710__S2.O0.ll')
TABLE = os.path.join('object-NEXT887', 'diff888', 'cjson.native.txt')
CASES = os.path.join('object-NEXT887', 'diff888', 'cases_888.py')


def modes():
    out = []
    for mc in (False, True):
        for po, la, nd in itertools.product((False, True), repeat=3):
            out.append(('D16 poison=%d layer=%d nodefault=%d movechk=%d' % (po, la, nd, mc),
                        dict(poison=po, layer=la, nodefault=nd, movechk=mc)))
    out.append(('C layer nodefault capvar', dict(layer=True, nodefault=True, capvar=True)))
    out.append(('H layer nodefault capvar +hardened', dict(layer=True, nodefault=True, capvar=True, movechk_join=True,
                                                           poison_join=True, movechk_formed=True)))
    return out


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


def value0(v):
    return v is not None and len(v) >= 2 and v[-1] == 0 and v[0] in ('int', 'bits')


def main(argv):
    T = load('T', argv[0])
    C = load('cases_888', CASES)
    # row 911 (PREDICTIONS-CJSON-DIFF-V1710): --ll PATH reads another .ll (default: the S2 stand-in, row 888's run); --kw A,B sets
    # T keywords True in every mode (row 910's voidret, boolnot). With neither, the run is row 888's.
    rest, ll, extra = argv[1:], LL, {}
    if '--ll' in rest:
        ll = rest[rest.index('--ll') + 1]
    if '--kw' in rest:
        extra = {k: True for k in rest[rest.index('--kw') + 1].split(',') if k}
    src = open(ll, encoding='utf-8').read()
    terms = {}
    for label, kw in modes():
        try:
            terms[label] = T.translate(src, **dict(kw, **extra))[0]
            print('MODE %-40s ACCEPTED' % label)
        except T.Reject as e:
            print('MODE %-40s REJECTED: %s' % (label, str(e)[:120]))
    print('population: %d cases (cases_888.size())' % C.size())
    if '--modes' in rest:
        return 0
    rows = []
    for line in open(TABLE, encoding='utf-8'):
        h, want = line.rstrip('\n').split(' -> ', 1)
        rows.append((C.unhex(h), want))
    print('table: %d rows' % len(rows))
    # row 893 (a non-author read's LOW 1 on row 888): a short, padded or re-ordered table was read green; the table must be the
    # population, in order (PREDICTIONS-CJSON-DIFF-GATE)
    keys, want_keys = [b for b, _ in rows], list(C.cases())
    if keys != want_keys:
        i = next((k for k, (x, y) in enumerate(zip(keys, want_keys)) if x != y), min(len(keys), len(want_keys)))
        print('REFUSED: the table is not cases_888.cases() in order: %d rows for %d cases, first difference at index %d'
              % (len(keys), len(want_keys), i))
        return 2
    total = agree = 0
    for label, kw in modes():
        if label not in terms:
            continue
        mc = kw.get('movechk') or kw.get('movechk_join')
        a = probe = 0
        firsts = []
        for b, want in rows:
            n = len(b) + 1
            H = {j: c for j, c in enumerate(b)}
            H[n - 1] = 0
            r = T.interp(terms[label], {'json': ('cap', 0)}, {'H': H, 'R': {0: n}})
            ok, how = False, ''
            if want.startswith('OK '):
                exp = bytes.fromhex(want[3:])
                if r[0] == 'done' and value0(r[1]):
                    Hs = r[3]['H']
                    ok = all(Hs.get(j) == exp[j] for j in range(n))
            elif want.startswith('ASAN:'):
                w = re.match(r'ASAN:\S+ READ at (\d+) of a (\d+)-byte region$', want)
                m = re.match(r'load index fault p=0 i=(-?\d+)$', r[1]) if r[0] == 'stuck' else None
                if w and m and int(w.group(2)) == n:
                    o, i = int(w.group(1)), int(m.group(1))
                    if i == o:
                        ok = True
                    elif mc and i == o - 1 and o - 1 >= n:
                        ok, how = True, 'PROBE'
            elif want == 'HANG':
                ok = r[0] == 'fuel'
            a += ok
            probe += how == 'PROBE'
            if not ok and len(firsts) < 3:
                got = r[:2] if r[0] != 'done' else ('done', r[1], 'H', [r[3]['H'].get(j) for j in range(n)])
                firsts.append('DIFFER %-6s | native %s | T %r' % (C.hexof(b), want, got))
        total += len(rows)
        agree += a
        print('%s %-40s agree %d of %d (PROBE form %d)' % ('AGREE ' if a == len(rows) else 'DIFFER', label, a, len(rows), probe))
        for f in firsts:
            print('    ' + f[:220])
    print('cjson_minify_diff: modes %d, runs %d, agree %d, differ %d' % (len(terms), total, agree, total - agree))
    return 0 if agree == total and total else 1


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
