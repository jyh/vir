#!/usr/bin/env python3
"""mk_cares_whole_s2.py — STATUS-vir row 792 S2-1 (PREDICTIONS-CARES-WHOLE-S2-1): the whole function's two INNER label loops, the
count loop (whole b23) and the copy loop (whole b34), PORTED from the 1.12.0 hardened writer's c8V and c19V
(Brownfield/GreenCaresFixedCvJV1.lean), with the SAME tactic text under named, counted edits. Nothing in the edits is typed:
- the term pair: cut_planner.EXTRA's `cares_encode_fixed_mcvj` (the writer) and `cares_whole_j` (the whole), each refused unless T
  regenerates its committed TL file;
- the tag offset: the writer's labels 4..29 equal the whole's 19..44 once trailing digits are stripped (refused otherwise): +15;
- the slot map: cares_whole_s2a.slot_map (S2a: same-named slots, the writer's buffer cap q0 -> the whole's heap cap `call`, the
  numbered phis in order); every other non-cap whole slot is FRAME, a section variable passed through unchanged;
- K, the header's size: the constant of the unique `x.q + K` in the whole's block 3 + 15 (`q += HFIXEDSZ`); the writer's q starts
  at its buffer's offset 0, the whole's at K, so the writer's `t ≤ p + 1` becomes `t ≤ p + 1 + K` and its room `z + 2 ≤ Lq` becomes
  `z + 2 + K ≤ Lc`.
The writer's `TFjV name q0 Ln Lq fn v0 hU N` becomes `TWl <the whole's section prefix> (N + 15)`, where TWl is TWV with the writer's
seven state arguments placed by the slot map and the frame and the two cells passed through. Every rename and edit is counted and
printed; a residual writer token (q0, Lq, TFjV, goFj, jFj, FatFj, vrunVJ, hU) refuses the output.
usage: python3 -I tools/mk_cares_whole_s2.py OUTDIR [--red]   (writes OUTDIR/GreenCaresWholeJV1.lean, and with --red
       OUTDIR/GreenCaresWholeJV1Red.lean: the same port under two mutants, the slot map's q and name.addr swapped, and the tags
       at +14; either file existing is refused)"""
import importlib.util
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
SRC = os.path.join(ROOT, 'Brownfield', 'GreenCaresFixedCvJV1.lean')
REGIONS = 'name call bufp buflenp'


def load(name):
    spec = importlib.util.spec_from_file_location(name, os.path.join(HERE, name + '.py'))
    m = importlib.util.module_from_spec(spec)
    sys.modules[name] = m
    spec.loader.exec_module(m)
    return m


def die(msg):
    sys.exit('REFUSED: ' + msg)


def strip_digits(s):
    return re.sub(r'\d+$', '', s)


def main(argv):
    outdir, red = argv[1], '--red' in argv[2:]
    CP = load('cut_planner')
    S2A = load('cares_whole_s2a')
    terms = {}
    for key in ('cares_encode_fixed_mcvj', 'cares_whole_j'):
        name, ll, flags, tl = [p for p in CP.EXTRA if p[0] == key][0]
        prog, info, same, *_ = CP.build(name, ll, flags, tl)
        if not same:
            die('T does not regenerate %s' % tl)
        terms[key] = (prog, info)
    (wp, wi), (hp, hi) = terms['cares_encode_fixed_mcvj'], terms['cares_whole_j']
    # the tag offset, from the labels
    wl, hl = [strip_digits(x) for x in wi['labels']], [strip_digits(x) for x in hi['labels']]
    off = 15
    if wl[4:30] != hl[4 + off:30 + off]:
        die('the writer\'s labels 4..29 are not the whole\'s %d..%d' % (4 + off, 29 + off))
    # K, from the whole's block 3 + off
    names = ['tag'] + [n for _, n in hi['layout']]
    qpos = names.index('q')

    def is_q(o):
        k, e = 0, o[1] if o[0] == 'fst' else None
        if e is None:
            return False
        while isinstance(e, tuple) and e[0] == 'snd':
            k, e = k + 1, e[1]
        return e == ('var', 'x') and k == qpos

    ks = set()

    def walk(o):
        if isinstance(o, tuple) and o:
            if o[0] == 'prim' and o[1] == 'add' and len(o[2]) == 2 and is_q(o[2][0]) and o[2][1][0] == 'int':
                ks.add(o[2][1][1])
            for x in o:
                walk(x)
        elif isinstance(o, list):
            for x in o:
                walk(x)
    bl = {k: b for k, _, b in CP.blocks_of(hp, hi, nodefault=True)}
    walk(bl[3 + off])
    if len(ks) != 1:
        die('block %d: the q offsets %s are not one constant' % (3 + off, sorted(ks)))
    K = ks.pop()
    # the slot map and the frame
    m, unmapped, wlay, hlay = S2A.slot_map(wi, hi)
    if unmapped:
        die('unmapped writer slots: %s' % unmapped)
    wkind = {n: c for c, n in wi['layout']}
    hkind = {n: c for c, n in hi['layout']}
    # the writer's TFjV binders, in its layout order without caps (sC's order): rv ln t m p b15 b31
    wbind = dict(zip([n for n in wlay if wkind[n] != 'cap'], ['rv', 'ln', 't', 'm', 'p', 'b15', 'b31']))
    if len(wbind) != 7:
        die('the writer has %d non-cap slots, TFjV binds 7' % len(wbind))
    image = {m[w]: b for w, b in wbind.items()}
    hnc = [n for n in hlay if hkind[n] != 'cap']
    frame = [n for n in hnc if n not in image]
    # binder types for the frame, from GreenCaresWholeJ's own sW binder list (generated from T's initial tuple)
    gw = open(os.path.join(ROOT, 'Brownfield', 'GreenCaresWholeJ.lean'), encoding='utf-8').read()
    sig = re.search(r'^def sW \(n : Nat\) (.*) : Atom₂ :=$', gw, re.M).group(1)
    btype = dict(re.findall(r'\((s_\w+) : ([^)]+)\)', sig))

    def sb(n):
        return 's_' + n.replace('.', '_')
    fb = ['f' + sb(n)[1:] for n in frame]                 # f_dnsclass, …
    fdecl = ' '.join('(%s : %s)' % (f, btype[sb(n)]) for f, n in zip(fb, frame))
    prefix = '%s Ln Lc fn v0 oC oB oL %s gB gL' % (REGIONS, ' '.join(fb))

    def twl_def(img, name='TWl'):
        state = ' '.join(img[n] if n in img else 'f' + sb(n)[1:] for n in hnc)
        return (f'/-- The writer\'s TFjV re-targeted (row 792 S2-1): the whole\'s value triple at tag n, the writer\'s seven state '
                f'arguments at the\n  whole\'s slots by S2a\'s map, the frame and the two cells passed through. -/\n'
                f'def {name} ({REGIONS} : Int) (Ln Lc : Nat) (fn : Int → Int) (v0 : Atom₂) (oC oB oL : Int → Int)\n'
                f'    {fdecl}\n    (gB gL : Int → Int)\n'
                f'    (n : Nat) (rv : BitVec 32) (ln : BitVec 64) (t m p : Int) (b15 b31 : Bool) (g : Int → Int) : Prop :=\n'
                f'  TWV {REGIONS} Ln Lc fn v0 oC oB oL n {state} g gB gL\n')

    # the source: c8V and c19V, from the first docstring after the section's `variable` line to the section's `end`
    src = open(SRC, encoding='utf-8').read().split('\n')
    vi = [i for i, s in enumerate(src) if s.startswith('variable (name q0 : Int)')]
    if len(vi) != 1:
        die('the source\'s section variable line is not unique')
    ei = [i for i in range(vi[0], len(src)) if src[i] == 'end'][0]
    body = '\n'.join(src[vi[0] + 1:ei]).strip('\n')
    opens = [s for s in src[:vi[0]] if s.startswith('open ') and s != 'open VIRC VIRL1 VIRL2']
    decls = re.findall(r'^theorem (\w+)', body, re.M)
    if decls != ['c8V', 'c19V']:
        die('the cut holds %s, not c8V and c19V' % decls)
    # bf-703: the writer's proof binds a local `hC`, which captured a section variable of the same name. Every name the port
    # ADDS to the section (beyond the writer's own name, Ln, fn, v0) must be absent from the source as an identifier.
    added = [x for x in prefix.split() if x not in ('name', 'Ln', 'fn', 'v0')]
    caught = [x for x in added if re.search(r"(?<![A-Za-z0-9_'.])" + re.escape(x) + r"(?![A-Za-z0-9_'])", body)]
    if caught:
        die('the port adds names the source binds: %s' % caught)

    def port(text, tagoff, twl='TWl', gooff=None):
        gooff = tagoff if gooff is None else gooff
        counts = {}

        def sub(label, pat, rep, t, flags=0):
            t2, n = re.subn(pat, rep, t, flags=flags)
            counts[label] = counts.get(label, 0) + n
            return t2
        t = text
        t = sub('TFjV->TWl', r'TFjV name q0 Ln Lq fn v0 hU (\d+)',
                lambda mm: '%s %s %d' % (twl, prefix, int(mm.group(1)) + tagoff), t)
        t = sub('unfold', r'unfold TFjV', 'unfold %s TWV' % twl, t)
        t = sub('goFj', r'goFj (\d+)', lambda mm: 'goWj %d' % (int(mm.group(1)) + gooff), t)
        t = sub('vrun', r'vrunVJ FatFj_subst', 'vrunVW FatWj_subst', t)
        t = sub('jFj', r'\bjFj\b', 'jWj', t)
        t = sub('q0->call', r'\bput(_snoc)? q0\b', lambda mm: 'put%s call' % (mm.group(1) or ''), t)
        t = sub('Lq->Lc', r'\(Lq : Int\)', '(Lc : Int)', t)
        t = sub('K:t<=p+1', r"t ≤ (p'?) \+ 1(?![0-9])", lambda mm: 't ≤ %s + 1 + %d' % (mm.group(1), K), t)
        t = sub('K:room', r'z \+ 2 ≤ \(Lc : Int\)', 'z + 2 + %d ≤ (Lc : Int)' % K, t)
        t = sub('names', r'^theorem c(8|19)V\b', lambda mm: 'theorem c%dW' % (int(mm.group(1)) + tagoff), t, re.M)
        # the prose: q0 inside a comment or docstring only (the residual check below still reads the code)
        n = [0]

        def prose(mm):
            s, k = re.subn(r'(?<![A-Za-z0-9_])q0(?![A-Za-z0-9_])', 'call', mm.group(0))
            n[0] += k
            return s
        t = re.sub(r'/-.*?-/|--[^\n]*', prose, t, flags=re.S)
        counts['prose q0->call'] = n[0]
        for tok in ('q0', 'Lq', 'TFjV', 'goFj', 'jFj', 'FatFj', 'vrunVJ', 'hU'):
            if re.search(r'(?<![A-Za-z0-9_])' + tok + r'(?![A-Za-z0-9_])', t):
                die('a residual writer token %s in the port' % tok)
        return t, counts

    green_body, counts = port(body, off)
    head = f'''/-
  STATUS-vir row 792 S2-1 (PREDICTIONS-CARES-WHOLE-S2-1; GENERATED by tools/mk_cares_whole_s2.py, do not edit): the whole
  function's two inner label loops, PORTED from the 1.12.0 hardened writer's c8V (count, whole b{8 + off}) and c19V (copy, whole
  b{19 + off}) in GreenCaresFixedCvJV1.lean, with the SAME tactic text under these counted edits: {', '.join('%s %d' % kv for kv in counts.items())}.
  The tags are +{off} (the labels 4..29 equal 19..44). The slot map is S2a's; the frame ({len(frame)} slots) and the two cells
  pass through. K = {K}: the whole's q starts at the header's end (b{3 + off}'s `q + {K}`), so the writer's `t ≤ p + 1` is
  `t ≤ p + 1 + {K}` and its room `z + 2 ≤ Lq` is `z + 2 + {K} ≤ Lc`.
-/
import Brownfield.GreenCaresV1
import Brownfield.GreenCaresWholeJ
'''

    def module(ns, tw_defs, bodytxt, axioms):
        return (f'\nnamespace {ns}\nopen VIRC VIRL1 VIRL2\n' + '\n'.join(opens) + '\nopen Brownfield.WJ (TWV goWj jWj FatWj_subst)\n\n'
                + tw_defs + '\nsection\nvariable (' + REGIONS + ' : Int) (Ln Lc : Nat) (fn : Int → Int) (v0 : Atom₂) '
                '(oC oB oL : Int → Int)\n    ' + fdecl + '\n    (gB gL : Int → Int)\n\n' + bodytxt + '\n\nend\n\nend ' + ns + '\n'
                + ''.join('\n#print axioms %s.%s' % (ns, a) for a in axioms) + ('\n' if axioms else ''))

    green = head + module('Brownfield.WJ', twl_def(image), green_body, ['c%dW' % (8 + off), 'c%dW' % (19 + off)])
    files = [('GreenCaresWholeJV1.lean', green)]
    if red:
        def swap(a, b):
            """The map with whole slots a and b exchanged (a frame slot is named by its binder)."""
            full = {n: image.get(n, 'f' + sb(n)[1:]) for n in hnc}
            full[a], full[b] = full[b], full[a]
            return full

        def suffixed(tw, gooff, sfx):
            b, _ = port(body, off, tw, gooff)
            return re.sub(r'^theorem c(\d+)W\b', r'theorem c\1W_' + sfx, b, flags=re.M)
        redtxt = (f'''/-
  STATUS-vir row 792 S2-1 (PREDICTIONS-CARES-WHOLE-S2-1; GENERATED by tools/mk_cares_whole_s2.py --red, do not edit): the port of
  GreenCaresWholeJV1 under three mutants, each a check that the green port is tied to the whole's term:
  (Q) TWlQ exchanges the whole's q and name.addr slots: the copy loop writes q, the count loop writes neither;
  (L) TWlL exchanges len and buflen: the count loop writes len, the copy loop writes neither;
  (T) every goWj tag at +{off - 1} instead of +{off} (the statements' tags stay at +{off}).
-/
import Brownfield.GreenCaresV1
import Brownfield.GreenCaresWholeJ
''' + module('Brownfield.WJRQ', twl_def(swap('q', 'name.addr'), 'TWlQ'), suffixed('TWlQ', off, 'Q'), [])
            + module('Brownfield.WJRL', twl_def(swap('len', 'buflen'), 'TWlL'), suffixed('TWlL', off, 'L'), [])
            + module('Brownfield.WJRT', twl_def(image), suffixed('TWl', off - 1, 'T'), []))
        files.append(('GreenCaresWholeJV1Red.lean', redtxt))
    for fn_, txt in files:
        with open(os.path.join(outdir, fn_), 'x', encoding='utf-8') as f:
            f.write(txt)
    print('wrote %s: off %d, K %d, frame %d (%s), edits %s' % (
        ', '.join(f for f, _ in files), off, K, len(frame), ' '.join(frame), counts))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
