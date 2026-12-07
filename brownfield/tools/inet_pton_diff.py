"""inet_pton_diff.py (STATUS-vir row 890, PREDICTIONS-INETPTON-DIFF): T's term for musl inet_pton v1.1.7 at row 887's stand-ins
S1..S6 (object-NEXT887/obj/musl_inet_pton_v117__S6.O0.ll) against the native ASan table (object-NEXT887/diff890/
inet.native.txt, written by run_native_890.py), case by case, in every MODE row 887 found T accepts S6 in.

usage (from brownfield/): python3 -I tools/inet_pton_diff.py T_PATH [--modes] [--ll PATH]   (rc 0 iff every run agrees)
  --modes: translate only (no table read, no interp); print each mode's verdict and the population size. The pin's dry step.
  --ll PATH: run T on PATH instead of S6's IR, against S6's native table (the mutants FIX6 and SHR0, mk_mutants_890.py).
MODES: the 8 of reach-standins.out: WIDE (every no-argument opt-in rule; reach_887.py's set) x framecap {0, 1} x one-region
{none, s:a0, a0:s}, and REC = cut_planner's one record key with one-region (dn_v1_j+dn_v2_j+dn_m2_j) at s:a0 and a0:s.
LAYOUT, as the native driver's (drive_inet_hex.c): one-region none = `two` (s a region of n = len + 1 cells at base 0, a0 a
region of a0len cells at base 1000); s:a0 = `sa` (ONE region of n + a0len cells at base 0, a0 entering as the OFFSET n);
a0:s = `as` (ONE region of a0len + n cells, s entering as the offset a0len). Every a0 cell is 0xAA before the call. Under
framecap the local `ip` is the caller's region of 8 cells at base 2000 (ARG_ip); without it T allocates `ip` itself.
A case agrees when:
  native `OK <ret> <hex>`  <->  T `done` with value ret (mod 2^32), and a0's cells equal <hex>'s bytes;
  native `ASAN:stack-buffer-overflow WRITE at o of a 16-byte 'ip'`  <->  T `store index fault p=P i=o/2`, P the ip region's
     base (2000 under framecap; else the base T's `alloc` takes, the end of the highest region before the call);
  native `HANG`  <->  T `fuel`.
LIMITS: one function; the population is cases_890.py's GRAMMAR-BUILT strings (not exhaustive) with the need_v4 cases
EXCLUDED (S6 drops v1.1.7's recursive IPv4 parse there); T's term is run by T's reference interpreter (llvm2s1.interp), not
by L1/L2's Lean semantics; the native side is Apple clang -O0 with ASan on this box, af constants this box's (2, 30).
"""
import importlib.util
import os
import re
import sys

LL = os.path.join('object-NEXT887', 'obj', 'musl_inet_pton_v117__S6.O0.ll')
TABLE = os.path.join('object-NEXT887', 'diff890', 'inet.native.txt')
CASES = os.path.join('object-NEXT887', 'diff890', 'cases_890.py')
WIDE = dict(layer=True, nodefault=True, capvar=True, movechk=True, poison_join=True, heapcap=True, outtag=True, gepchain=True,
            retheap=True, ptreq=True, intphi=True, liveload=True)
A0B, IPB = 1000, 2000


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


def modes():
    sys.path.insert(0, 'tools')
    cp = load('cut_planner', os.path.join('tools', 'cut_planner.py'))
    rec = {}
    for e in list(cp.PROGRAMS) + list(cp.EXTRA):
        rec.setdefault(tuple(sorted(dict(e[2]).items())), []).append(e[0])
    keys = [k for k in rec if 'oneregion' in dict(k)]
    if len(keys) != 1:
        sys.exit('REFUSED: cut_planner has %d record keys with one-region, not 1' % len(keys))
    out = []
    for fc in (False, True):
        for orr in (None, 's:a0', 'a0:s'):
            kw = dict(WIDE, framecap=fc)
            if orr:
                kw['oneregion'] = orr
            out.append(('WIDE framecap=%d one-region=%s' % (fc, orr), kw, orr))
    for orr in ('s:a0', 'a0:s'):
        kw = dict(dict(keys[0]), oneregion=orr)
        out.append(('REC %s one-region=%s' % ('+'.join(rec[keys[0]]), orr), kw, orr))
    return out


def setup(af, s, a0len, orr, framecap):
    n = len(s) + 1
    H, R = {}, {}
    if orr is None:
        R[0], R[A0B] = n, a0len
        sb, ab = 0, A0B
        args = {'s': ('cap', 0), 'a0': ('cap', A0B)}
    elif orr == 's:a0':
        R[0] = n + a0len
        sb, ab = 0, n
        args = {'s': ('cap', 0), 'a0': n}
    else:
        R[0] = a0len + n
        sb, ab = a0len, 0
        args = {'a0': ('cap', 0), 's': a0len}
    for j, c in enumerate(s):
        H[sb + j] = c
    H[sb + n - 1] = 0
    for j in range(a0len):
        H[ab + j] = 0xAA
    if framecap:
        R[IPB] = 8
        for j in range(8):
            H[IPB + j] = 0
        args['ip'] = ('cap', IPB)
    args['af'] = af
    ipbase = IPB if framecap else max(b + k for b, k in R.items())
    return H, R, args, ab, ipbase


def main(argv):
    T = load('T', argv[0])
    C = load('cases_890', CASES)
    ll = argv[argv.index('--ll') + 1] if '--ll' in argv else LL
    src = open(ll, encoding='utf-8').read()
    terms = {}
    for label, kw, _ in modes():
        try:
            terms[label] = T.translate(src, **kw)[0]
            print('MODE %-60s ACCEPTED' % label)
        except T.Reject as e:
            print('MODE %-60s REJECTED: %s' % (label, str(e)[:100]))
    print('population: %d cases (cases_890.size()); object %s' % (C.size(), os.path.basename(ll)))
    if '--modes' in argv:
        return 0
    rows = []
    for line in open(TABLE, encoding='utf-8'):
        h, want = line.rstrip('\n').split(' -> ', 1)
        af, hx = h.split(' ')
        rows.append((int(af), C.unhex(hx), want))
    print('table: %d rows' % len(rows))
    if [(af, s) for af, s, _ in rows] != list(C.cases()):
        print('REFUSED: the table is not cases_890 in order')
        return 2
    total = agree = 0
    for label, kw, orr in modes():
        if label not in terms:
            continue
        a, firsts, tally = 0, [], {}
        for af, s, want in rows:
            a0len = C.a0len(af)
            H, R, args, ab, ipbase = setup(af, s, a0len, orr, kw.get('framecap', False))
            r = T.interp(terms[label], args, {'H': H, 'R': R})
            ok = False
            if want.startswith('OK '):
                _, ret, hx = want.split(' ')
                exp = bytes.fromhex(hx)
                if r[0] == 'done' and r[1] is not None and (r[1][-1] - int(ret)) % 2 ** 32 == 0:
                    ok = all(r[3]['H'].get(ab + j) == exp[j] for j in range(a0len))
            elif want.startswith('ASAN:stack-buffer-overflow WRITE'):
                w = re.match(r"ASAN:stack-buffer-overflow WRITE at (\d+) of a 16-byte 'ip'$", want)
                m = re.match(r'store index fault p=(\d+) i=(-?\d+)$', r[1]) if r[0] == 'stuck' else None
                ok = bool(w and m and int(m.group(1)) == ipbase and 2 * int(m.group(2)) == int(w.group(1)))
            elif want == 'HANG':
                ok = r[0] == 'fuel'
            a += ok
            if not ok:
                kinds = '%s vs T %s' % (want.split(' at ')[0] if want.startswith('ASAN') else ' '.join(want.split()[:2]),
                                        r[0] if r[0] != 'done' else 'done %s' % (r[1][-1] if r[1] else None))
                tally[kinds] = tally.get(kinds, 0) + 1
            if not ok and len(firsts) < 3:
                got = r[:2] if r[0] != 'done' else ('done', r[1], 'a0', [r[3]['H'].get(ab + j) for j in range(a0len)])
                firsts.append('DIFFER %d %-22s | native %s | T %r' % (af, C.hexof(s), want, got))
        total += len(rows)
        agree += a
        print('%s %-60s agree %d of %d' % ('AGREE ' if a == len(rows) else 'DIFFER', label, a, len(rows)))
        for k in sorted(tally):
            print('    differ kind: %-60s x%d' % (k, tally[k]))
        for f in firsts:
            print('    ' + f[:240])
    print('inet_pton_diff: modes %d, runs %d, agree %d, differ %d' % (len(terms), total, agree, total - agree))
    return 0 if agree == total and total else 1


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
