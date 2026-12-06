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

    if '--v2' in argv[2:]:
        return v2(outdir, red, prefix, fdecl, off, K, bl, names)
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


SRC2 = os.path.join(ROOT, 'Brownfield', 'GreenCaresFixedCvJV2.lean')


def jumps(o, out):
    """Every `self` jump's target tag in o."""
    if isinstance(o, tuple) and o:
        if o[0] == 'app' and o[1] == ('var', 'self') and o[2][0] == 'pair' and o[2][1][0] == 'int':
            out.append(o[2][1][1])
        for x in o:
            jumps(x, out)
    elif isinstance(o, list):
        for x in o:
            jumps(x, out)
    return out


def jump_state(o):
    """The state components (tag first) of the first `self` application in o."""
    if isinstance(o, tuple) and o:
        if o[0] == 'app' and o[1] == ('var', 'self'):
            comps, p = [], o[2]
            while isinstance(p, tuple) and p[0] == 'pair':
                comps.append(p[1])
                p = p[2]
            return comps
        for x in o:
            r = jump_state(x)
            if r:
                return r
    elif isinstance(o, list):
        for x in o:
            r = jump_state(x)
            if r:
                return r
    return None


def v2(outdir, red, prefix, fdecl, off, K, bl, names):
    """row 792 S2-2 (PREDICTIONS-CARES-WHOLE-S2-2): v16 and o4V of GreenCaresFixedCvJV2.lean as v31W and o19W, their exits
    continuation-passing (Hfail at block 55 with retval 8; Hok at block 46 with the prefix before the root 0), the post
    abstract (v0 oC oB oL), and the four whole exit blocks as lemmas w21 w32 w43 w45. Writes GreenCaresWholeJV2.lean (and with
    --red, GreenCaresWholeJV2Red.lean)."""
    src = open(SRC2, encoding='utf-8').read().split('\n')
    vi = [i for i, s in enumerate(src) if s == 'variable (name q0 : Int) (Ln Lq : Nat) (fn fq : Int → Int)']
    if len(vi) != 1:
        die('V2: the section variable line is not unique')
    opens = [s for s in src[:vi[0]] if s.startswith('open ') and s != 'open VIRC VIRL1 VIRL2']

    def doc_before(i):
        return max(j for j in range(i) if src[j].startswith('/--'))
    i16 = [i for i, s in enumerate(src) if s.startswith('theorem v16 ')][0]
    i0 = [i for i, s in enumerate(src) if s.startswith('theorem v0V ')][0]
    body = '\n'.join(src[doc_before(i16):doc_before(i0)]).rstrip('\n')
    if re.findall(r'^theorem (\w+)', body, re.M) != ['v16', 'o4V']:
        die('V2: the cut is not v16 and o4V')
    # the whole's exit blocks, read from T: b21 and b32 set retval to 8 and jump to 55; b43 and b45 jump to 46, nothing set
    rpos = names.index('retval')
    for k, tgt, rv in ((21, 55, ('bits', 32, 8)), (32, 55, ('bits', 32, 8)), (43, 46, None), (45, 46, None)):
        js = sorted(set(jumps(bl[k], [])))
        st = jump_state(bl[k])
        if js != [tgt] or (rv is not None and st[rpos] != rv):
            die('V2: b%d jumps to %s with retval %r; the lemma assumes %d and %r' % (k, js, st[rpos], tgt, rv))
    P_ = prefix
    hfail = ('∀ (P : List Nat) (ln : BitVec 64) (t m p : Int) (b15 b31 : Bool), Out = P → Ok = false →\n'
             '      TWl %s 55 8#32 ln t m p b15 b31 (put call P fq)' % P_)
    hok = ('∀ (P : List Nat) (rv : BitVec 32) (ln : BitVec 64) (t m p : Int) (b15 b31 : Bool), Out = P ++ [0] → Ok = true →\n'
           '      (P.length : Int) = t → TWl %s 46 rv ln t m p b15 b31 (put call P fq)' % P_)
    WPOST = 'name q0 Ln Lq fn (bv32 (retC (Out, Ok))) (put q0 Out fq)'
    exact = [   # (label, the writer's text, the port's), each must occur EXACTLY once
        ('call c8V', 'c8V ' + WPOST, 'c23W ' + P_),
        ('call c19V', 'c19V ' + WPOST, 'c34W ' + P_),
        ('call v16', "v16 name q0 Ln Lq fn fq Out Ok P rv _ t m p' b15' b31 ht0 htL hP hC64 ?_ ?_",
         "v31W %s fq Out Ok P rv _ t m p' b15' b31 ht0 htL hP hC64 Hfail ?_ ?_" % P_),
        ('exit v17', 'exact jFj (v17 name q0 Ln Lq fn fq P _ _ _ _ _ _ _) rfl rfl',
         'exact jWj (w32 %s fq P _ _ _ _ _ _ _ (Hfail P _ _ _ _ _ _ rfl rfl)) rfl rfl' % P_),
        ('exit v6', 'exact jFj (v6 name q0 Ln Lq fn fq P _ _ _ _ _ _ _) rfl rfl',
         'exact jWj (w21 %s fq P _ _ _ _ _ _ _ (Hfail P _ _ _ _ _ _ rfl rfl)) rfl rfl' % P_),
        ('exit v28', "exact jFj (v28 name q0 Ln Lq fn fq _ _ _ t'' m p'' b15' b31'' ht0'' (by omega) hWt) rfl rfl",
         "exact jWj (w43 %s fq _ _ _ t'' m p'' b15' b31'' (Hok _ _ _ t'' m p'' b15' b31'' rfl rfl hWt)) rfl rfl" % P_),
        ('exit v30', 'exact jFj (v30 name q0 Ln Lq fn fq P _ _ _ _ _ _ _ ht0 htL hP) rfl rfl',
         'exact jWj (w45 %s fq P _ _ _ _ _ _ _ (Hok P _ _ _ _ _ _ _ rfl rfl hP)) rfl rfl' % P_),
        ('name v16', 'theorem v16 (', 'theorem v%dW (' % (16 + off)),
        ('name o4V', 'theorem o4V (', 'theorem o%dW (' % (4 + off)),
        ('Hfail into v16', '(hP : (P.length : Int) = t) (hC64 : C < 2 ^ 64)\n',
         '(hP : (P.length : Int) = t) (hC64 : C < 2 ^ 64)\n    (Hfail : %s)\n' % hfail),
        ('Hfail, Hok into o4V', 'fn (name + j) ≤ 255) :\n    ∀ (k : Nat) (ln : BitVec 64)',
         'fn (name + j) ≤ 255)\n    (Hfail : %s)\n    (Hok : %s) :\n    ∀ (k : Nat) (ln : BitVec 64)' % (hfail, hok)),
        # bf-706: the writer derives `0 ≤ m` from `0 ≤ t → t ≤ m`; under K (`t ≤ m + K`) it does not follow, so the whole's outer
        # invariant states it: a premise in o19W's chain, its intro, and the induction call's argument (by omega: m' = p'' + 1)
        ('0 ≤ m into o4V', 'k = (z - m).toNat → 0 ≤ t → t ≤ m →', 'k = (z - m).toNat → 0 ≤ t → 0 ≤ m → t ≤ m →'),
        ('0 ≤ m intro', 'intro ln t m p b15 b31 P hk ht0 htm hmz hP hOut hOk',
         'intro ln t m p b15 b31 P hk ht0 hm0 htm hmz hP hOut hOk'),
        ('0 ≤ m to ih', "rfl ht0'' htp'' (by omega) hWt ?_ ?_", "rfl ht0'' (by omega) htp'' (by omega) hWt ?_ ?_"),
    ]
    counts, t = {}, body
    for label, old, new in exact:
        n = t.count(old)
        if n != 1:
            die('V2: %s: the writer\'s text occurs %d times' % (label, n))
        t = t.replace(old, new)
        counts[label] = 1

    def sub(label, pat, rep, flags=0):
        nonlocal t
        t, n = re.subn(pat, rep, t, flags=flags)
        counts[label] = n
    sub('TFjV->TWl', re.escape('TFjV ' + WPOST) + r' (\d+)', lambda mm: 'TWl %s %d' % (P_, int(mm.group(1)) + off))
    sub('unfold', r'unfold TFjV', 'unfold TWl TWV')
    sub('goFj', r'goFj (\d+)', lambda mm: 'goWj %d' % (int(mm.group(1)) + off))
    sub('vrun', r'vrunVJ FatFj_subst', 'vrunVW FatWj_subst')
    sub('jFj', r'\bjFj\b', 'jWj')
    sub('q0->call', r'\bput(_snoc)? q0\b', lambda mm: 'put%s call' % (mm.group(1) or ''))
    sub('Lq->Lc', r'\(Lq : Int\)', '(Lc : Int)')
    sub('K:t<=m', r't ≤ m(?= →)', 't ≤ m + %d' % K)
    sub('K:room', r'z \+ 2 ≤ \(Lc : Int\)', 'z + 2 + %d ≤ (Lc : Int)' % K)
    n = [0]
    pmap = {'q0': 'call', 'c8V': 'c%dW' % (8 + off), 'c19V': 'c%dW' % (19 + off), 'v16': 'v%dW' % (16 + off),
            'o4V': 'o%dW' % (4 + off), 'v6': 'w21', 'v17': 'w32', 'v28': 'w43', 'v30': 'w45'}

    def prose(mm):
        s, k = re.subn(r'(?<![A-Za-z0-9_])(' + '|'.join(pmap) + r')(?![A-Za-z0-9_])', lambda x: pmap[x.group(1)], mm.group(0))
        n[0] += k
        return s
    t = re.sub(r'/-.*?-/|--[^\n]*', prose, t, flags=re.S)
    counts['prose names'] = n[0]
    for tok in ('q0', 'Lq', 'TFjV', 'goFj', 'jFj', 'FatFj', 'vrunVJ', 'retC', 'v6', 'v16', 'v17', 'v28', 'v30', 'c8V', 'c19V',
                'o4V'):
        if re.search(r'(?<![A-Za-z0-9_])' + tok + r'(?![A-Za-z0-9_])', t):
            die('V2: a residual writer token %s in the port' % tok)
    added = [x for x in (P_ + ' Hfail Hok hm0').split() if x not in ('name', 'Ln', 'fn', 'v0')]
    caught = [x for x in added if re.search(r"(?<![A-Za-z0-9_'.])" + re.escape(x) + r"(?![A-Za-z0-9_'])", body)]
    if caught:
        die('V2: the port adds names the source binds: %s' % caught)

    def exits(sfx='', bad=8, okt=46):
        out = ''
        for k, why in ((21, "a '.' where a label starts"), (32, 'a label over 63 bytes')):
            out += f'''
/-- Block {k} ({why}): retval := 8 (ARES_EBADNAME), then block 55; in CPS. -/
theorem w{k}{sfx} (P : List Nat) (rv : BitVec 32) (ln : BitVec 64) (t m p : Int) (b15 b31 : Bool)
    (H : TWl {P_} 55 {bad}#32 ln t m p b15 b31 (put call P fq)) :
    TWl {P_} {k} rv ln t m p b15 b31 (put call P fq) := by
  unfold TWl TWV; refine goWj {k} rfl rfl rfl ?_; vrunVW FatWj_subst
  exact jWj H rfl rfl
'''
        for k, why in ((43, 'the last label ended at the name\'s zero'), (45, 'the name ended where a label would start')):
            out += f'''
/-- Block {k} ({why}): then block 46 (the root label), nothing changed; in CPS. -/
theorem w{k}{sfx} (P : List Nat) (rv : BitVec 32) (ln : BitVec 64) (t m p : Int) (b15 b31 : Bool)
    (H : TWl {P_} {okt} rv ln t m p b15 b31 (put call P fq)) :
    TWl {P_} {k} rv ln t m p b15 b31 (put call P fq) := by
  unfold TWl TWV; refine goWj {k} rfl rfl rfl ?_; vrunVW FatWj_subst
  exact jWj H rfl rfl
'''
        return out

    section = ('section\nvariable (name call bufp buflenp : Int) (Ln Lc : Nat) (fn : Int → Int) (v0 : Atom₂) '
               '(oC oB oL : Int → Int)\n    ' + fdecl + '\n    (gB gL : Int → Int) (fq : Int → Int)\n')
    edits = ', '.join('%s %d' % kv for kv in counts.items())
    green = (f'''/-
  STATUS-vir row 792 S2-2 (PREDICTIONS-CARES-WHOLE-S2-2; GENERATED by tools/mk_cares_whole_s2.py --v2, do not edit): the
  whole function's OUTER label loop (whole b{4 + off}) and its length test (b{16 + off}), PORTED from the 1.12.0 hardened writer's
  o4V and v16 (GreenCaresFixedCvJV2.lean), the writer's own post (`retC (Out, Ok)`, `put q0 Out fq`) made ABSTRACT (v0 oC oB oL)
  and its exits continuation-passing: Hfail, the triple at block 55 with retval 8 and the heap holding Out (= P), and Hok, the
  triple at block 46 with the heap holding P where Out = P ++ [0] (the whole writes its root 0 at b46). The whole's four exit
  blocks are w21 w32 (retval 8, to 55) and w43 w45 (to 46), each read from T. Edits, counted: {edits}. K = {K}.
-/
import Brownfield.GreenCaresV2
import Brownfield.GreenCaresWholeJV1

namespace Brownfield.WJ
open VIRC VIRL1 VIRL2
''' + '\n'.join(opens) + '\n\n' + section + exits() + '\n' + t + '\n\nend\n\nend Brownfield.WJ\n'
             + ''.join('\n#print axioms Brownfield.WJ.%s' % a for a in ('w21', 'w32', 'w43', 'w45', 'v%dW' % (16 + off),
                                                                        'o%dW' % (4 + off))) + '\n')
    files = [('GreenCaresWholeJV2.lean', green)]
    if red:
        redtxt = (f'''/-
  STATUS-vir row 792 S2-2 (PREDICTIONS-CARES-WHOLE-S2-2; GENERATED by tools/mk_cares_whole_s2.py --v2 --red, do not edit): the
  four exit lemmas of GreenCaresWholeJV2 under two mutants, beside green twins: (8) w21_8/w32_8 continue at 55 with retval 0,
  not 8; (46) w43_46/w45_46 continue at block 47, not 46; (g) the twins, unchanged.
-/
import Brownfield.GreenCaresWholeJV1

namespace Brownfield.WJR2
open VIRC VIRL1 VIRL2
open Brownfield.SU (put)
open Brownfield.WJ (TWl TWV goWj jWj FatWj_subst)

''' + section + exits('_g') + exits('_8', bad=0) + exits('_46', okt=47) + '\nend\n\nend Brownfield.WJR2\n')
        files.append(('GreenCaresWholeJV2Red.lean', redtxt))
    for fn_, txt in files:
        with open(os.path.join(outdir, fn_), 'x', encoding='utf-8') as f:
            f.write(txt)
    print('wrote %s: off %d, K %d, edits %s' % (', '.join(f for f, _ in files), off, K, counts))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
