#!/usr/bin/env python3
"""mk_dn_wit.py — STATUS-vir row 841 (PREDICTIONS-DN-R; PRICE-MUSL-DN-0B stage R): the witness stores for the refutation of musl
v1.1.1's __dn_expand (CVE-2014-3484) in Lean, GENERATED so no byte in them is typed:
- the cases: object-MUSL/dn_census.py's TARGETED rows, IMPORTED and selected by tag (T1 the overflow, T6 the control), refused
  unless exactly one row matches;
- the store: two regions allocated in the order base, dest (L2's `alloc`: each base the largest live end, 0 first); base holds
  the case's message, dest max(space, 0) cells of 0xAA, dn_native.c's fill (refused unless that file's memset says 0xAA);
- the arguments: end = the message's length, src and space as the case gives them (B1's ASSUMED contract: end and src are
  offsets into base's region within its length; refused otherwise);
- the outcomes: T's own interpreter on the EXACT stage-0a terms (refused unless T regenerates Brownfield/TL_dn_expand_mcvj.lean
  and TL_dn_expand_fixed_mcvj.lean byte for byte, at mk_dn_0a.py's flags), from that store, printed with T's step count. They are
  the PREDICTIONS' inputs; Lean's step counts may differ.
usage: python3 -I tools/mk_dn_wit.py [--h | --p5e] [OUT.lean]   (any cwd; OUT must not exist; without OUT, print only)
--h (row 842, PREDICTIONS-DN-H, stage H): the witness D3 = census case T2, the hang (a compression pointer to itself), for
  Brownfield/DnExpandWitH.lean; without a mode the output is row 841's D1/D2, byte for byte.
--p5e (row 860 P5e, PREDICTIONS-MUSL-ITEM5-P5E): the witnesses D5 = census case T4 (CLAMP) and D6 = census case T11 (BOUND),
  for Brownfield/DnExpandWitP5E.lean."""
import hashlib
import importlib.util
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
SEL = [('D1', 'T1', 'the overflow: two labels, 8 bytes out, space 4'),
       ('D2', 'T6', 'the control: the plain name "a"')]
SEL_H = [('D3', 'T2', 'the hang: a compression pointer to itself')]
SEL_P5E = [('D5', 'T4', 'the clamp: 255 bytes out, space 300'),
           ('D6', 'T11', 'the bound: a pointer into itself, then "a"')]
TERMS = [('v1', 'object-MUSL/dn_expand.O0.ll', 'dn_expand_mcvj'),
         ('v2', 'object-MUSL/dn_expand_fixed.O0.ll', 'dn_expand_fixed_mcvj')]
FILL = 0xAA


def load(path, name, argv=None):
    spec = importlib.util.spec_from_file_location(name, path)
    m = importlib.util.module_from_spec(spec)
    sys.modules[name] = m
    old = sys.argv
    if argv is not None:
        sys.argv = argv
    try:
        spec.loader.exec_module(m)
    finally:
        sys.argv = old
    return m


def main(argv):
    mode = argv[1] if len(argv) > 1 and argv[1] in ('--h', '--p5e') else None
    if mode:
        argv = argv[:1] + argv[2:]
    hmode = mode == '--h'
    if any(a.startswith('-') for a in argv[1:]):
        sys.exit('REFUSED: usage: mk_dn_wit.py [--h | --p5e] [OUT.lean]')
    sel = {None: SEL, '--h': SEL_H, '--p5e': SEL_P5E}[mode]
    if 'memset(dest, 0xAA,' not in open(os.path.join(ROOT, 'object-MUSL', 'dn_native.c'), encoding='utf-8').read():
        sys.exit('REFUSED: dn_native.c does not fill dest with 0xAA')
    CP = load(os.path.join(HERE, 'cut_planner.py'), 'cut_planner')
    D0A = load(os.path.join(HERE, 'mk_dn_0a.py'), 'mk_dn_0a')
    flags = dict([p for p in CP.EXTRA if p[0] == 'cares_whole_j'][0][2], **D0A.MUSL)
    T = load(os.path.join(HERE, 'llvm2s1.py'), 'T')
    dnc = load(os.path.join(ROOT, 'object-MUSL', 'dn_census.py'), 'dn_census', ['dn_census.py', '-'])
    progs = {}
    for rel, ll, lname in TERMS:
        prog, info, _t = T.translate(open(os.path.join(ROOT, ll)).read(), **flags)
        want = open(os.path.join(ROOT, 'Brownfield', 'TL_%s.lean' % lname), 'rb').read()
        if T.lean_file(prog, info, lname).encode('utf-8') != want:
            sys.exit('REFUSED: T does not regenerate TL_%s.lean' % lname)
        progs[rel] = prog
        print('TL_%s IDENTICAL (%d B sha256/12=%s)' % (lname, len(want), hashlib.sha256(want).hexdigest()[:12]))
    lean = []
    for name, tag, what in sel:
        hit = [c for c in dnc.TARGETED if c[0].split(' ')[0] == tag]
        if len(hit) != 1:
            sys.exit('REFUSED: census case %s found %d times' % (tag, len(hit)))
        cname, msg, src, space = hit[0]
        end, cap = len(msg), max(space, 0)
        if not 0 <= src <= end or cap == 0:
            sys.exit('REFUSED: %s breaks B1\'s contract or has an empty dest region' % tag)
        dest = [FILL] * cap
        pB, pD = 0, len(msg)   # L2's alloc: base first at 0, dest at base's end
        H = {pB + i: b for i, b in enumerate(msg)}
        H.update({pD + j: b for j, b in enumerate(dest)})
        args = {'base': ('cap', pB), 'dest': ('cap', pD), 'end': end, 'src': src, 'space': space}
        res = {}
        for rel, _, _ in TERMS:
            r = T.interp(progs[rel], args, {'H': dict(H), 'R': {pB: len(msg), pD: cap}}, fuel=400000)
            if r[0] == 'stuck':
                res[rel] = 'STUCK at step %d: %s' % (r[2], r[1])
            elif r[0] == 'done':
                v = r[1]
                res[rel] = 'DONE at step %d returning %d' % (r[2], T._sx(v[2], 32)) if v[0] == 'bits' else 'DONE %r' % (v,)
            else:
                res[rel] = 'FUEL'
        print('%s (%s, %s): base@%d=%s dest@%d=%d x %02x; end %d src %d space %d; v1 %s; v2 %s' % (
            name, tag, what, pB, ','.join('%02x' % b for b in msg), pD, cap, FILL, end, src, space, res['v1'], res['v2']))
        lean.append('/-- %s: census case %s, %s. base at %d (%d bytes), dest at %d (%d cells of 0x%02X); end %d, src %d, space %d.\n'
                    '  T, from this store: v1.1.1 %s; v1.1.2 %s. -/\n'
                    'def msg%s : List Int := %s\ndef dest%s : List Int := %s\n'
                    'def bB%s : Int := %d\ndef bD%s : Int := %d\ndef end%s : Int := %d\ndef src%s : Int := %d\ndef space%s : Int := %d\n'
                    % (name, tag, what, pB, len(msg), pD, cap, FILL, end, src, space, res['v1'], res['v2'],
                       name, msg, name, dest, name, pB, name, pD, name, end, name, src, name, space))
    if len(argv) > 1:
        if mode == '--p5e':
            head = ('/- GENERATED by brownfield/tools/mk_dn_wit.py --p5e from object-MUSL/dn_census.py\'s TARGETED cases T4 and T11\n'
                    '  (row 860 P5e, PREDICTIONS-MUSL-ITEM5-P5E). Do not edit; regenerate. Each witness: the message (base\'s bytes) and\n'
                    '  dest\'s cells, allocated in that order, the two bases L2\'s alloc gives them (DnItem5Nec checks each by the kernel\n'
                    '  against `Store.nextBase`), and the Int arguments end, src, space. T\'s outcomes are its interpreter\'s on the exact TL\n'
                    '  terms; Lean\'s steps may differ. ASSUMED (B1): end and src are offsets into base\'s region within its length (each\n'
                    '  witness meets it). -/\n\n')
        elif hmode:
            head = ('/- GENERATED by brownfield/tools/mk_dn_wit.py --h from object-MUSL/dn_census.py\'s TARGETED case T2 (row 842,\n'
                    '  PREDICTIONS-DN-H). Do not edit; regenerate. The witness: the message (base\'s bytes) and dest\'s cells, allocated\n'
                    '  in that order, the two bases L2\'s alloc gives them (DivergeDnExpand checks each by the kernel against\n'
                    '  `Store.nextBase`), and the Int arguments end, src, space. T\'s outcomes are its interpreter\'s on the exact TL terms\n'
                    '  (FUEL: no outcome in 400000 steps); Lean\'s steps may differ. ASSUMED (B1): end and src are offsets into base\'s\n'
                    '  region within its length (the witness meets it). -/\n\n')
        else:
            head = ('/- GENERATED by brownfield/tools/mk_dn_wit.py from object-MUSL/dn_census.py\'s TARGETED cases (row 841,\n'
                    '  PREDICTIONS-DN-R). Do not edit; regenerate. Each witness: the message (base\'s bytes) and dest\'s cells, allocated in\n'
                    '  that order, the two bases L2\'s alloc gives them (RefuteDnExpand checks each by the kernel against `Store.nextBase`),\n'
                    '  and the Int arguments end, src, space. T\'s outcomes are its interpreter\'s on the exact TL terms; Lean\'s steps may\n'
                    '  differ. ASSUMED (B1): end and src are offsets into base\'s region within its length (each witness meets it). -/\n\n')
        txt = head + 'namespace Brownfield.DNW\n\n' + '\n'.join(lean) + '\nend Brownfield.DNW\n'
        with open(argv[1], 'x', encoding='utf-8') as f:
            f.write(txt)
        print('wrote %s (%d B)' % (os.path.basename(argv[1]), len(txt.encode('utf-8'))))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
