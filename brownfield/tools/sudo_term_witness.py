#!/usr/bin/env python3
"""sudo_term_witness.py — row 542 (PREDICTIONS-T-SUDO TS7): T's term for the four narrowed sudo files against the native matrix.

usage: sudo_term_witness.py PATH_TO_llvm2s1.py      (rc 0 every run agrees; 1 otherwise)
For each of object-SUDO/unescape_one{,_fixed,_m1,_m2}.O0.ll, in `--layer --no-default` with movechk off and on, it runs T's
reference interpreter on W0-W3, with from at cap 0 (Lf cells) and user_args at cap 100 (Lu cells, zero). The witnesses' bytes and
sizes are PARSED from object-SUDO/main_sudo.c, and each cell's expected outcome is PARSED from object-SUDO/ASAN-sudo.out (the
native run). Neither is typed here. TS7's rule maps a native line to the term's expected outcome:
  READ 1 from+k        -> `load index fault p=0 i=k` (both movechk settings)
  WRITE 1 user_args+k  -> `store index fault p=100 i=k` (movechk off); `load index fault p=100 i=k` (movechk on: to's probe)
  RESULT NULL          -> done, pair (bool false) (int 0)
  RESULT b0 b1 ...     -> done, pair (bool true) (int 0), and user_args's cells 100, 101, ... equal b0, b1, ...
"""
import importlib.util
import os
import re
import sys

here = os.path.dirname(os.path.abspath(__file__))
obj = os.path.join(here, '..', 'object-SUDO')
spec = importlib.util.spec_from_file_location('T', sys.argv[1])
T = importlib.util.module_from_spec(spec)
spec.loader.exec_module(T)


def c_bytes(lit):
    """A C string literal's bytes, for the two escapes main_sudo.c uses (backslash, NUL); any other escape is refused."""
    out, i = [], 0
    while i < len(lit):
        if lit[i] == '\\':
            nxt = lit[i + 1]
            if nxt not in '\\0':
                raise SystemExit('sudo_term_witness: escape \\%s not handled' % nxt)
            out.append(92 if nxt == '\\' else 0)
            i += 2
        else:
            out.append(ord(lit[i]))
            i += 1
    return out


src = open(os.path.join(obj, 'main_sudo.c')).read()
W = {m.group(1): (c_bytes(m.group(2)), int(m.group(3)), int(m.group(4)))
     for m in re.finditer(r'\{"(W\d)", "((?:[^"\\]|\\.)*)", (\d+), (\d+)\}', src)}
native = {}
for ln in open(os.path.join(obj, 'ASAN-sudo.out')):
    m = re.match(r'^(\S+) (W\d) rc=-?\d+ (.+)$', ln.strip())
    if m:
        native[(m.group(1), m.group(2))] = m.group(3)
if len(W) != 4 or len(native) != 16:
    raise SystemExit('sudo_term_witness: parsed %d witnesses and %d native cells, not 4 and 16' % (len(W), len(native)))


def expected(line, movechk):
    m = re.match(r'^(READ|WRITE) 1 (from|user_args)\+(\d+)$', line)
    if m:
        base = 0 if m.group(2) == 'from' else 100
        kind = 'load' if m.group(1) == 'READ' or movechk else 'store'
        return ('stuck', '%s index fault p=%d i=%s' % (kind, base, m.group(3)))
    if line == 'RESULT NULL':
        return ('done', ('pair', ('bool', False), ('int', 0)), None)
    m = re.match(r'^RESULT((?: [0-9a-f]{2})+)$', line)
    if m:
        return ('done', ('pair', ('bool', True), ('int', 0)), [int(b, 16) for b in m.group(1).split()])
    raise SystemExit('sudo_term_witness: native line %r not understood' % line)


bad = runs = 0
for f in ('unescape_one', 'unescape_one_fixed', 'unescape_one_m1', 'unescape_one_m2'):
    ll = open(os.path.join(obj, f + '.O0.ll')).read()
    for movechk in (False, True):
        try:
            prog = T.translate(ll, poison=False, layer=True, nodefault=True, movechk=movechk)[0]
        except T.Reject as e:
            bad += 4
            runs += 4
            print('%s movechk=%s: REJECTED: %s DIFFER (x4)' % (f, movechk, e))
            continue
        for w in ('W0', 'W1', 'W2', 'W3'):
            bs, lf, lu = W[w]
            H = {j: bs[j] for j in range(lf)}
            H.update({100 + j: 0 for j in range(lu)})
            r = T.interp(prog, {'user_args': ('cap', 100), 'size': lu, 'from': ('cap', 0)}, {'H': H, 'R': {0: lf, 100: lu}})
            e = expected(native[(f, w)], movechk)
            if e[0] == 'stuck':
                ok = r[0] == 'stuck' and r[1] == e[1]
                got = r[:2]
            else:
                ok = r[0] == 'done' and r[1] == e[1] and (e[2] is None or [r[3]['H'][100 + j] for j in range(len(e[2]))] == e[2])
                got = r[:2] if r[0] != 'done' else ('done', r[1], [r[3]['H'][100 + j] for j in range(lu)])
            runs += 1
            bad += 0 if ok else 1
            print('%s %s movechk=%s: native %r | term %r %s' % (f, w, movechk, native[(f, w)], got, 'AGREE' if ok else 'DIFFER'))
print('sudo_term_witness: %d runs, %d DIFFER' % (runs, bad))
sys.exit(1 if bad else 0)
