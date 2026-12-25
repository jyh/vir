#!/usr/bin/env python3
"""mk_unesc_w_wit.py — STATUS-vir row 822 (PREDICTIONS-UNESC-W-R): the witness stores for the refutation of sudo 1.9.5p1's
set_cmnd W twin (CVE-2021-3156) in Lean, GENERATED so no byte in them is typed:
- the bytes: rows of object-SUDO/w_cases.txt (row 818's differential), each selected by its REL, S1 and AV fields, refused
  unless exactly one row matches;
- the store: four regions allocated in the order NewArgv, s1, s2, call (L2's `alloc`: each base is the largest live end, 0 first),
  NewArgv holding the AV tags, s1 and s2 their bytes, call (the heap region, heapcap's contract: the size the sizing loop asks,
  sum of strlen + 1 over the arguments) holding zeros, as L2's alloc leaves it;
- the outcomes: T's own interpreter (tools/llvm2s1.py `interp`) on the EXACT terms (refused unless T regenerates
  Brownfield/TL_unesc_w_mcvj.lean and TL_unesc_w_fixed_mcvj.lean byte for byte, at mk_unesc_w_0a.py's FLAGS), from that store,
  printed with T's step count. They are the PREDICTIONS' inputs; Lean's own step counts may differ (D6: Lean 500 pinned over T's 335).
Under --in-tag the caller's pointer array holds TAGS (0 NULL, j the caller's string s_j), not addresses, so the program is not
byte-for-byte sudo's caller.
usage: python3 -I tools/mk_unesc_w_wit.py [OUT.lean]   (run from brownfield/; OUT must not exist; without OUT, print only)"""
import hashlib
import importlib.util
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)

# (name, REL, S1, AV, what it is): a SELECTION of w_cases.txt rows; the bytes come from the row
SEL = [('W1', 'p1', '61,5c,00', '0,1,0', 'the CVE: s1 ends in a backslash ("a\\\\")'),
       ('W2', 'p1', '5c,00', '0,1,2,0', 'the second CVE input: s1 is a lone backslash, then s2'),
       ('W3', 'p1', '61,62,00', '0,1,2,0', 'the control store: no backslash')]
TERMS = {'p1': 'unesc_w_mcvj', 'p2': 'unesc_w_fixed_mcvj'}
LL = {'p1': 'object-SUDO/unescape_w.O0.ll', 'p2': 'object-SUDO/unescape_fixed_w.O0.ll'}


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


def strlen(b):
    return b.index(0) if 0 in b else None


def witnesses():
    rows = [l.split() for l in open(os.path.join(ROOT, 'object-SUDO', 'w_cases.txt')).read().splitlines()
            if l.strip() and not l.startswith('#')]
    out = []
    for name, rel, s1h, avh, what in SEL:
        hit = [r for r in rows if r[0] == rel and r[1] == s1h and r[3] == avh]
        if len(hit) != 1:
            sys.exit('REFUSED: %d rows of w_cases.txt match %s %s %s (want exactly 1)' % (len(hit), rel, s1h, avh))
        r = hit[0]
        s = {1: [int(x, 16) for x in r[1].split(',')], 2: [int(x, 16) for x in r[2].split(',')]}
        av = [int(t) for t in r[3].split(',')]
        args_ = []
        for t in av[1:]:
            if t == 0:
                break
            args_.append(t)
        lens = [strlen(s[t]) for t in args_]
        if any(n is None for n in lens):
            sys.exit('REFUSED: %s names a string with no NUL (no heap size)' % name)
        size = sum(n + 1 for n in lens)
        regs = [('NewArgv', av), ('s1', s[1]), ('s2', s[2]), ('call', [0] * size)]
        base, end = {}, 0
        for nm, cells in regs:   # L2's alloc: the largest live end, 0 first
            base[nm] = end
            end = end + len(cells)
        out.append((name, what, regs, base, size))
    return out


def main(argv):
    T = load(os.path.join(HERE, 'llvm2s1.py'), 'T')
    W0A = load(os.path.join(HERE, 'mk_unesc_w_0a.py'), 'W0A')
    progs, notes = {}, []
    for rel, lname in TERMS.items():
        prog, info, _t = T.translate(open(os.path.join(ROOT, LL[rel])).read(), **W0A.FLAGS)
        tl = os.path.join(ROOT, 'Brownfield', 'TL_%s.lean' % lname)
        want = open(tl, 'rb').read()
        if T.lean_file(prog, info, lname).encode('utf-8') != want:
            sys.exit('REFUSED: T does not regenerate %s' % tl)
        progs[rel] = prog
        notes.append('TL_%s IDENTICAL (%d B sha256/12=%s)' % (lname, len(want), hashlib.sha256(want).hexdigest()[:12]))
    for n in notes:
        print(n)
    ws = witnesses()
    lean = []
    for name, what, regs, base, size in ws:
        H, R = {}, {}
        for nm, cells in regs:
            R[base[nm]] = len(cells)
            for j, c in enumerate(cells):
                H[base[nm] + j] = c
        args = {nm: ('cap', base[nm]) for nm, _ in regs}
        print('%s (%s): %s; heap size %d' % (name, what, ', '.join('%s@%d=%s' % (nm, base[nm], ','.join('%02x' % c for c in cells))
                                                                    for nm, cells in regs), size))
        res = {}
        for rel in ('p1', 'p2'):
            r = T.interp(progs[rel], args, {'H': dict(H), 'R': dict(R)})
            if r[0] == 'stuck':
                res[rel] = 'STUCK at step %d: %s' % (r[2], r[1])
            elif r[0] == 'done':
                res[rel] = 'DONE at step %d: %r' % (r[2], r[1])
            else:
                res[rel] = 'FUEL %r' % (r,)
            print('  %s %s: %s' % (rel, TERMS[rel], res[rel]))
        cells = dict(regs)
        sel = dict((s[0], s) for s in SEL)[name]
        lean.append('/-- %s, %s (w_cases.txt `%s %s %s`): NewArgv at %d, s1 at %d, s2 at %d, call at %d (size %d).\n'
                    '  T, from this store: p1 %s; p2 %s. -/\n'
                    'def tags%s : List Int := %s\ndef s1%s : List Int := %s\ndef s2%s : List Int := %s\ndef heap%s : List Int := %s\n'
                    'def bN%s : Int := %d\ndef b1%s : Int := %d\ndef b2%s : Int := %d\ndef bC%s : Int := %d\n'
                    % (name, what.replace('\\\\', '\\'), sel[1], sel[2], sel[3],
                       base['NewArgv'], base['s1'], base['s2'], base['call'], size, res['p1'], res['p2'],
                       name, cells['NewArgv'], name, cells['s1'], name, cells['s2'], name, cells['call'],
                       name, base['NewArgv'], name, base['s1'], name, base['s2'], name, base['call']))
    if len(argv) > 1:
        out = argv[1]
        if os.path.exists(out):
            sys.exit('REFUSED: %s exists' % out)
        txt = ('/- GENERATED by brownfield/tools/mk_unesc_w_wit.py from object-SUDO/w_cases.txt (row 822, PREDICTIONS-UNESC-W-R).\n'
               '  Do not edit; regenerate. Each witness: NewArgv\'s TAGS, s1\'s and s2\'s bytes, the heap region call\'s cells (zeros, the\n'
               '  size the sizing loop asks), allocated in that order, and the four bases L2\'s alloc gives them (bN, b1, b2, bC: each the\n'
               '  largest live end, 0 first; RefuteUnescW checks each by the kernel against `Store.nextBase`).\n'
               '  T\'s outcomes are its interpreter\'s on the exact TL terms; Lean\'s step counts may differ.\n'
               '  DECLARED: under --in-tag the caller\'s pointer array holds TAGS\n'
               '  (0 NULL, j the caller\'s string s_j), not addresses, so the program is not byte-for-byte sudo\'s caller. -/\n\n'
               'namespace Brownfield.SRW\n\n' + '\n'.join(lean) + '\nend Brownfield.SRW\n')
        with open(out, 'x') as f:
            f.write(txt)
        print('wrote %s (%d B)' % (out, len(txt.encode('utf-8'))))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
