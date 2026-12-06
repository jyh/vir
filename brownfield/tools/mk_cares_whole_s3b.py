#!/usr/bin/env python3
"""mk_cares_whole_s3b.py — STATUS-vir row 801 stage S3b (PREDICTIONS-CARES-WHOLE-X86-S3B): class C of PLAN-CARES-WHOLE-X86-S3,
the whole of c-ares's blocks b15..b45 in range (stage 3, `SrcInRange`), PORTED from the 1.12.0 hardened writer's SrcFj.lean
(S2B/SrcFj.lean, row 738) with the SAME tactic text under named, counted edits, onto the skeleton's frame (S2B/SrcWj0.lean).

usage: python3 -I tools/mk_cares_whole_s3b.py [--outdir DIR]   (writes DIR/Brownfield/S2B/SrcWj1.lean and
       DIR/attempts/SrcWj1Red.lean, each opened 'x'; default DIR this tree). Refuses (rc 2) on any unexpected shape or count.

READ, never typed:
- the term pair (cut_planner.EXTRA's `cares_encode_fixed_mcvj` and `cares_whole_j`, each refused unless T regenerates its TL
  file), the tag offset (+15: the writer's labels 1..29 against the whole's 16..44, trailing digits stripped), and S2a's slot
  map (tools/cares_whole_s2a.py: same-named slots, the writer's q0 -> the whole's `call`);
- K, the header's size: the unique constant of `q + K` in the whole's block 3 + 15 (as row 792's mk_cares_whole_s2.py reads it);
- the frame: SRW's own binder list (S2B/SrcWj0.lean), checked against the whole's layout; the 13 slots outside the map's image
  are section variables `f_…`, passed through by every ported block (S2a: the 26 EQUAL blocks pass them unchanged).
THE PORT (SrcFj's 36 declarations): 30 by text, 6 not ported.
- Not ported: f32R (ret; the whole's default is the skeleton's w55R), f31R (the writer's while.end, whose whole image b46 is
  class D: a CPS hypothesis H46 here), f30R and f28R (each only jumps to 31: the whole's b45 and b43 are written as CPS exits,
  as row 792's V2 port wrote them), f3R and f0R (S2a's DIFF blocks b18 and b15, written by hand).
- By text, under the counted edits printed at the end: the writer's block k is the whole's k + 15 (theorem names fN -> w(N+15),
  SRF tags, goR tags, hypothesis names HN); SRF R q0 name -> SRWl (the frame prefix); jR -> jRWn (the in-range fact tried
  STRUCTURALLY first, `inR_of_noPrim rfl`, then hinr: the skeleton's ADDENDUM 1 and card first-timeout-uncaught);
  `vrunRSNJ FatFj_subst` -> `vrunRSNJ WJ.FatWj_subst` (the writer's own stepper; class C has no select).
- K (code only): `t ≤ p + 1` -> `t ≤ p + 1 + K` (the copy loop), `t ≤ m` -> `t ≤ m + K` with `0 ≤ m` stated (the outer loop;
  row 792's bf-706: under K, 0 ≤ m no longer follows from 0 ≤ t ≤ m), and t's bound `2 ^ 60` -> `2 ^ 61` (q reaches Ln + 13).
- The two DIFF exits b21 and b32 (retval 8 -> 55, where the writer set -1 -> 32) by renaming f32R's call to w55R's.
- The outer loop (w19R) takes H46, the in-range fact at block 46 for every state with 0 ≤ t ≤ 2 ^ 61, and reaches it
  through w43R and w45R.
Hand (4): w43R, w45R (to 46, nothing changed; CPS), w18R (b18: q += K, its movechk guard and call's probe), w15R (b15: the
writer's entry, but the state is passed through, so the load is name[m]; it assembles 16, 17, 18 and the outer loop).
The red (attempts/SrcWj1Red.lean): w22R's text whole with ONE change, its successor's p slot named t where block 22 sets
p := name.addr (a slot-map mutant at a single-arm jump). Its predicted line:col is printed (the last `rfl` of that line).
ADDENDUM 2 (after bf-802 and probe bf-803): ONE change, jRWn's default. bf-802 was red at w40R only, over its 200000 budget. bf-803
read w40R's walk at 129,300 heartbeats through every round but the whole declaration at 238,644, and w33R (green) at 192,803: the
two jumps cost ~55k each. A jump state is 24 projections of the 24-slot state plus one prim (q + 1), so `inR_of_noPrim rfl` fails and
hinr pays for the whole atom. The default now splits pairs at default transparency, closes each prim-free component by
`inR_of_noPrim rfl`, and hands only what is left to hinr.
"""
import importlib.util
import os
import re
import sys

TOOLS = os.path.dirname(os.path.abspath(__file__))
HERE = os.path.dirname(TOOLS)
SRC = 'Brownfield/S2B/SrcFj.lean'
SKEL = 'Brownfield/S2B/SrcWj0.lean'
OFF = 15
COMMENT = re.compile(r'/-.*?-/|--[^\n]*', re.S)


def refuse(msg):
    print('mk_cares_whole_s3b: REFUSED, ' + msg, file=sys.stderr)
    sys.exit(2)


def load(name):
    spec = importlib.util.spec_from_file_location(name, os.path.join(TOOLS, name + '.py'))
    m = importlib.util.module_from_spec(spec)
    sys.modules[name] = m
    spec.loader.exec_module(m)
    return m


def strip_digits(s):
    return re.sub(r'\d+$', '', s)


def split_code(text):
    """[(is_comment, segment)] covering text."""
    out, pos = [], 0
    for m in COMMENT.finditer(text):
        out.append((False, text[pos:m.start()]))
        out.append((True, m.group(0)))
        pos = m.end()
    out.append((False, text[pos:]))
    return out


def sub_where(text, pat, rep, comments, flags=0):
    """re.subn on the code segments (comments=False) or the comment segments (comments=True) only."""
    n, parts = 0, []
    for is_c, seg in split_code(text):
        if is_c == comments:
            seg, k = re.subn(pat, rep, seg, flags=flags)
            n += k
        parts.append(seg)
    return ''.join(parts), n


def main(argv):
    outdir = HERE
    if argv[1:2] == ['--outdir'] and len(argv) == 3:
        outdir = argv[2]
    elif len(argv) > 1:
        refuse('usage: [--outdir DIR]')
    CP = load('cut_planner')
    S2A = load('cares_whole_s2a')
    terms = {}
    for key in ('cares_encode_fixed_mcvj', 'cares_whole_j'):
        name, ll, flags, tl = [p for p in CP.EXTRA if p[0] == key][0]
        prog, info, same, *_ = CP.build(name, ll, flags, tl)
        if not same:
            refuse('T does not regenerate %s' % tl)
        terms[key] = (prog, info)
    (wp, wi), (hp, hi) = terms['cares_encode_fixed_mcvj'], terms['cares_whole_j']
    wl, hl = [strip_digits(x) for x in wi['labels']], [strip_digits(x) for x in hi['labels']]
    # b0 is the writer's `entry` against the whole's if.end43 (S2a's DIFF b0/b15, written by hand here), so 1..29
    if wl[1:30] != hl[1 + OFF:30 + OFF]:
        refuse('the writer\'s labels 1..29 are not the whole\'s %d..%d (digits stripped)' % (1 + OFF, 29 + OFF))
    # K, from the whole's block 3 + OFF, as mk_cares_whole_s2.py reads it
    lay = ['tag'] + [n for _, n in hi['layout']]
    qpos = lay.index('q')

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
    walk(bl[3 + OFF])
    if len(ks) != 1:
        refuse('block %d: the q offsets %s are not one constant' % (3 + OFF, sorted(ks)))
    K = ks.pop()
    # the slot map, the image of the writer's seven state binders, and the frame
    m, unmapped, wlay, hlay = S2A.slot_map(wi, hi)
    if unmapped:
        refuse('unmapped writer slots: %s' % unmapped)
    wkind = {n: c for c, n in wi['layout']}
    hkind = {n: c for c, n in hi['layout']}
    wbind = dict(zip([n for n in wlay if wkind[n] != 'cap'], ['rv', 'ln', 't', 'm', 'p', 'b15', 'b31']))
    if len(wbind) != 7:
        refuse('the writer has %d non-cap slots, SRF binds 7' % len(wbind))
    image = {m[w]: b for w, b in wbind.items()}
    hnc = [n for n in hlay if hkind[n] != 'cap']

    def sb(n):
        return 's_' + n.replace('.', '_')
    skel = open(os.path.join(HERE, SKEL), encoding='utf-8').read()
    sd = re.search(r'^def SRW \(R : Finmap \(fun _ : Int => Nat\)\) \(name call bufp buflenp : Int\) \(k : Nat\) (.*) : Prop :=$',
                   skel, re.M)
    if not sd:
        refuse('no SRW def in %s' % SKEL)
    sbind = re.findall(r'\((s_\w+) : ([^)]*)\)', sd.group(1))
    if [b for b, _ in sbind] != [sb(n) for n in hnc]:
        refuse('SRW\'s binders %s are not the whole\'s non-cap layout %s' % ([b for b, _ in sbind], [sb(n) for n in hnc]))
    btype = dict(sbind)
    frame = [n for n in hnc if n not in image]
    fb = ['f' + sb(n)[1:] for n in frame]
    fdecl = ' '.join('(%s : %s)' % (f, btype[sb(n)]) for f, n in zip(fb, frame))
    SP = 'R name call bufp buflenp ' + ' '.join(fb)          # SRWl's frame prefix
    FR = SP + ' Ln hf hLn'                                   # a section theorem's explicit prefix
    srw_args = ' '.join(image[n] if n in image else 'f' + sb(n)[1:] for n in hnc)
    us = ' '.join(['_'] * len(hnc))
    print('K %d; image %s; frame %d: %s' % (K, ', '.join('%s->%s' % (b, n) for n, b in image.items()), len(frame),
                                              ' '.join(frame)))

    # the source: the section body of SrcFj.lean, cut into declarations at each docstring
    src = open(os.path.join(HERE, SRC), encoding='utf-8').read().split('\n')
    vi = [i for i, s in enumerate(src) if s.startswith('variable (R : Finmap (fun _ : Int => Nat)) (q0 name : Int) (Ln : Nat)')]
    if len(vi) != 1 or src[vi[0] + 1] != 'include hf hLn':
        refuse('the source\'s section header is not the expected variable + include pair')
    ei = [i for i in range(vi[0], len(src)) if src[i] == 'end'][0]
    starts = [i for i in range(vi[0] + 2, ei) if src[i].startswith('/--')]
    decls = []
    for a, b in zip(starts, starts[1:] + [ei]):
        txt = '\n'.join(src[a:b]).rstrip('\n')
        nm = re.findall(r'^theorem (\w+)', txt, re.M)
        if len(nm) != 1:
            refuse('a declaration chunk holds %s' % nm)
        decls.append((nm[0], txt))
    names = [n for n, _ in decls]
    DROP = ['f32R', 'f31R', 'f30R', 'f28R', 'f3R', 'f0R']
    if len(names) != 36 or any(d not in names for d in DROP):
        refuse('SrcFj\'s section holds %d declarations %s' % (len(names), names))
    keep = [(n, t) for n, t in decls if n not in DROP]
    body = '\n\n'.join(t for _, t in keep)
    # bf-703: every name the port ADDS must be absent from the source body as an identifier
    added = ['call', 'bufp', 'buflenp', 'SRWl', 'jRWn', 'le61', 'hm0', 'H31'] + fb
    caught = [x for x in added if re.search(r"(?<![A-Za-z0-9_'.])" + re.escape(x) + r"(?![A-Za-z0-9_'])", body)]
    if caught:
        refuse('the port adds names the source binds: %s' % caught)

    counts = {}

    def exact(label, old, new, n=1):
        nonlocal body
        c = body.count(old)
        if c != n:
            refuse('%s: the writer\'s text occurs %d times, expected %d' % (label, c, n))
        body = body.replace(old, new)
        counts[label] = c

    def code(label, pat, rep, n=None, flags=0):
        nonlocal body
        body, c = sub_where(body, pat, rep, False, flags)
        if n is not None and c != n:
            refuse('%s: %d substitutions, expected %d' % (label, c, n))
        counts[label] = c

    def prose(label, pat, rep, flags=0):
        nonlocal body
        body, c = sub_where(body, pat, rep, True, flags)
        counts[label] = c

    # (1) EXACT edits, in the writer's vocabulary (block 31 is the whole's 46 after the tag map)
    h31 = ('(H31 : ∀ (ln : BitVec 64) (t m p : Int) (b15 b31 : Bool), 0 ≤ t → t ≤ 2 ^ 60 →\n'
           '      SRF R q0 name 31 rv ln t m p b15 b31)')
    exact('outer: H46 premise', 'theorem f4R (rv : BitVec 32) :\n', 'theorem f4R (rv : BitVec 32)\n    %s :\n' % h31)
    exact('outer: 0 ≤ m and K', 'k = ((Ln : Int) - m).toNat → 0 ≤ t → t ≤ m →',
          'k = ((Ln : Int) - m).toNat → 0 ≤ t → 0 ≤ m → t ≤ m + %d →' % K)
    exact('outer: intro', 'intro ln t m p b15 b31 hk ht0 htm hmL', 'intro ln t m p b15 b31 hk ht0 hm0 htm hmL')
    exact('outer: ih', "rfl h0'' htp'' (by omega)", "rfl h0'' (by omega) htp'' (by omega)")
    exact('outer: exit b28 -> CPS', "f28R R q0 name Ln hf hLn rv ln' t'' m p'' b15' b31'' h0'' (le60 (by omega))",
          "f28R R q0 name Ln hf hLn rv ln' t'' m p'' b15' b31'' (H31 ln' t'' m p'' b15' b31'' h0'' (le60 (by omega)))")
    exact('outer: exit b30 -> CPS', 'f30R R q0 name Ln hf hLn rv ln t m p b15 b31 ht0 (le60 (by omega))',
          'f30R R q0 name Ln hf hLn rv ln t m p b15 b31 (H31 ln t m p b15 b31 ht0 (le60 (by omega)))')
    exact('exits b6/b17: ret -1 -> retval 8', 'f32R R q0 name Ln hf hLn _ ln t m p b15 b31',
          'w55R R name call bufp buflenp %s' % us, n=2)
    exact('exits b6/b17: prose', '`ret -1` (block 32)', 'retval := 8 (ARES_EBADNAME), then block 32', n=2)
    # the two loops' docstrings restate their bounds with K (prose; the code edits are below)
    exact('prose: copy-loop bounds', '0 ≤ t ≤ p + 1. A pass', '0 ≤ t ≤ p + 1 + %d. A pass' % K)
    exact('prose: copy-loop store', '(block 25; t ≤ p + 1 ≤ Ln)', '(block 25; t ≤ p + 1 + %d ≤ Ln + %d)' % (K, K))
    exact('prose: outer bounds', '(Ln − m).toNat: 0 ≤ t ≤ m ≤ Ln.', '(Ln − m).toNat: 0 ≤ t ≤ m + %d, 0 ≤ m ≤ Ln.' % K)
    exact('prose: outer store', '(block 18; t ≤ m < Ln)', '(block 18; t ≤ m + %d < Ln + %d)' % (K, K))
    exact('prose: outer return', "with t' ≤ p + 1 = m'.", "with t' ≤ p + 1 + %d = m' + %d. Both exits, blocks 28 and 30, "
          "jump to block 31, the CPS hypothesis H31." % (K, K))
    # (2) K and t's bound, CODE only
    code('K: t ≤ p + 1', r"t ≤ (p'?) \+ 1(?![0-9])", lambda mm: 't ≤ %s + 1 + %d' % (mm.group(1), K), n=3)
    code('t bound 2^60 -> 2^61 (premise)', r'htL : t ≤ 2 \^ 60', 'htL : t ≤ 2 ^ 61', n=2)
    code('t bound 2^60 -> 2^61 (numeral)', r'have h60 : t ≤ 1152921504606846976 := htL',
         'have h60 : t ≤ 2305843009213693952 := htL', n=2)
    code('t bound 2^60 -> 2^61 (H46)', r'0 ≤ t → t ≤ 2 \^ 60 →', '0 ≤ t → t ≤ 2 ^ 61 →', n=1)
    code('le60 -> le61', r'\ble60\b', 'le61')
    # (3) the tag map and the frame, CODE only
    code('SRF -> SRWl', r'\bSRF R q0 name (\d+)\b', lambda mm: 'SRWl %s %d' % (SP, int(mm.group(1)) + OFF))
    code('calls', r'\bf(\d+)([RB]) R q0 name Ln hf hLn\b', lambda mm: 'w%d%s %s' % (int(mm.group(1)) + OFF, mm.group(2), FR))
    code('names', r'^theorem f(\d+)([RB])\b', lambda mm: 'theorem w%d%s' % (int(mm.group(1)) + OFF, mm.group(2)),
         flags=re.M)
    code('hypothesis names', r"\bH(\d+)\b", lambda mm: 'H%d' % (int(mm.group(1)) + OFF))
    code('goR', r'\bgoR (\d+)\b', lambda mm: 'goRW %d' % (int(mm.group(1)) + OFF))
    code('jR -> jRWn', r'\bjR\b', 'jRWn')
    code('stepper', r'vrunRSNJ FatFj_subst\b', 'vrunRSNJ WJ.FatWj_subst')
    # (4) the prose: block numbers +15 (32 -> 55), names, q0 -> call; the docstrings' heads carry both labels
    def blk(k):
        return 55 if k == 32 else k + OFF

    def head(mm):
        k = int(mm.group(1))
        if k >= 30:
            refuse('a ported docstring heads block %d' % k)
        return '/-- Block %d (%s, the writer\'s b%d %s)' % (k + OFF, hi['labels'][k + OFF], k, mm.group(2))
    prose('prose: docstring heads', r'^/-- Block (\d+) \(([^)]*)\)', head, flags=re.M)
    prose('prose: block numbers', r'\b(block|blocks|then|and) (\d+)\b',
          lambda mm: '%s %d' % (mm.group(1), blk(int(mm.group(2)))))
    prose('prose: names', r"\b(f(\d+)([RB])|H(\d+))(?=[^A-Za-z0-9_])",
          lambda mm: ('w%d%s' % (int(mm.group(2)) + OFF, mm.group(3))) if mm.group(2) else 'H%d' % (int(mm.group(4)) + OFF))
    prose('prose: q0 -> call', r'(?<![A-Za-z0-9_])q0(?![A-Za-z0-9_])', 'call')
    # (H31 is NOT a residual: the writer's H16 is the whole's H31; the inserted H31 became H46 in the same injective pass)
    for tok in ('q0', 'SRF', 'FatFj_subst', 'goR', 'jR', 'le60', 'sC', 'bv32', 'f32R'):
        for is_c, seg in split_code(body):
            if not is_c and re.search(r'(?<![A-Za-z0-9_.])' + tok + r'(?![A-Za-z0-9_])', seg):
                refuse('a residual writer token %s in the port\'s code' % tok)
    if re.search(r'\bf\d+[RB]\b', ''.join(s for c, s in split_code(body) if not c)):
        refuse('a residual writer theorem name in the port\'s code')

    hdr = ('/-\n  STATUS-vir row 801 stage S3b (PREDICTIONS-CARES-WHOLE-X86-S3B; GENERATED by tools/mk_cares_whole_s3b.py, do not edit):\n'
           '  class C of PLAN-CARES-WHOLE-X86-S3, the whole of c-ares ares_create_query\'s blocks b15..b45 in range (`SrcInRange`),\n'
           '  PORTED from the 1.12.0 hardened writer\'s SrcFj.lean (30 of its 36 declarations by text) onto the skeleton\'s frame\n'
           '  SRW (S2B/SrcWj0.lean). The writer\'s block k is the whole\'s k + %d. S2a\'s slot map places the writer\'s seven state\n'
           '  arguments (`SRWl`); the frame\'s %d slots are section variables, passed through. K = %d (the header): the writer\'s\n'
           '  `t ≤ p + 1` is `t ≤ p + 1 + %d`, its `t ≤ m` is `t ≤ m + %d` with `0 ≤ m` stated, and t\'s bound is 2 ^ 61. b21 and b32\n'
           '  exit to 55 with retval 8. Block 46 (class D) is a CPS hypothesis. By hand: w43R, w45R, w18R (q += %d), w15R (the entry).\n'
           '  Docstrings are the writer\'s with block numbers, names and q0 mapped, and the two loops\' bounds restated with K.\n'
           '  Edits, counted: %s.\n-/\n'
           % (OFF, len(frame), K, K, K, K, ', '.join('%s %d' % kv for kv in counts.items())))
    pre = '''import Brownfield.S2B.SrcWj0

namespace Brownfield.SRCWJ
open VIRC VIRL1 VIRL2 Brownfield Brownfield.SR Brownfield.SRS Brownfield.SRN

/-- SrcFj's `SRF` re-targeted: block k's entry is in range on every store with region map R, the writer's seven state
  arguments at the whole's slots by S2a's map, the frame passed through. -/
def SRWl (R : Finmap (fun _ : Int => Nat)) (name call bufp buflenp : Int) %(fdecl)s
    (k : Nat) (rv : BitVec 32) (ln : BitVec 64) (t m p : Int) (b15 b31 : Bool) : Prop :=
  SRW R name call bufp buflenp k %(srw)s

/-- `jRW` with its in-range fact tried STRUCTURALLY first (`inR_of_noPrim rfl` never reads a payload), then `hinr`: the
  skeleton's ADDENDUM 1 (bf-796) and card first-timeout-uncaught (the cheap check before the one that can time out).
  ADDENDUM 2 (bf-803): a jump state that holds one prim (`q + 1`) is SPLIT at default transparency first, each prim-free
  component closed by `inR_of_noPrim rfl`, so only the prim reaches `hinr`. On the 24-slot state hinr alone cost ~55k a jump. -/
theorem jRWn {σ : Store} {a a' v : Atom₂} (h : SrcInRange (.app WJ.FatWj a', σ)) (ha : Atom.eval a = some v)
    (ha' : Atom.eval a' = some v) (hA : Atom.InR₂ a := by first | exact inR_of_noPrim rfl | ((repeat' (first | exact inR_of_noPrim rfl | refine inR_pair ?_ ?_)); all_goals hinr [WJ.sW])) :
    SrcInRange (.app WJ.FatWj a, σ) :=
  jumpR h ha ha' hA

/-- t's bound in the port: q reaches Ln + 13 (K = %(K)d), so 2 ^ 61; omega reads the numeral. -/
theorem le61 {x : Int} (h : x ≤ 2305843009213693952) : x ≤ 2 ^ 61 := h

section
variable (R : Finmap (fun _ : Int => Nat)) (name call bufp buflenp : Int) %(fdecl)s
    (Ln : Nat) (hf : R.lookup name = some Ln) (hLn : Ln ≤ 2 ^ 60)
include hf hLn
''' % dict(fdecl=fdecl, srw=srw_args, K=K)
    sig = '(rv : BitVec 32) (ln : BitVec 64) (t m p : Int) (b15 b31 : Bool)'

    def cps_exit(k, wk, doc):
        return '''
/-- Block %d (%s, the writer's b%d's place): %s; then block 46, nothing changed; in CPS (block 46 is class D). -/
theorem w%dR %s (H46 : SRWl %s 46 rv ln t m p b15 b31) :
    SRWl %s %d rv ln t m p b15 b31 := by
  intro σ hσ
  refine goRW %d rfl rfl rfl ?_; vrunRSNJ WJ.FatWj_subst
  exact jRWn (H46 _ (by assumption)) rfl rfl
''' % (k, hi['labels'][k], wk, doc, k, sig, SP, SP, k, k)
    hand_top = (cps_exit(43, 28, 'the last label ended at the name\'s zero')
                + cps_exit(45, 30, 'the name ended where a label would start'))
    h46 = ('(H46 : ∀ (ln : BitVec 64) (t m p : Int) (b15 b31 : Bool), 0 ≤ t → t ≤ 2 ^ 61 →\n'
           '      SRWl %s 46 rv ln t m p b15 b31)' % SP)
    hand_end = '''
/-- Block 18 (%(l18)s, the writer's b3's place; a DIFF by S2a): `q += %(K)d` (HFIXEDSZ), its movechk guard on t + %(K)d decided
  or split from 0 ≤ t, call's probe at t + %(K1)d, then block 19 at t + %(K)d. -/
theorem w18R %(sig)s (h0 : 0 ≤ t) (htL : t ≤ 2 ^ 61)
    (H19 : SRWl %(SP)s 19 rv ln (t + %(K)d) m p b15 b31) : SRWl %(SP)s 18 rv ln t m p b15 b31 := by
  intro σ hσ
  have h60 : t ≤ 2305843009213693952 := htL
  refine goRW 18 rfl rfl rfl ?_; vrunRSNJ WJ.FatWj_subst
  all_goals exact jRWn (H19 _ (by assumption)) rfl rfl

/-- Block 15 (%(l15)s, the writer's b0's place; a DIFF by S2a): name[m] loaded, a data test (`== '.'`, a constant), split:
  block 16 or block 18, each at the SAME state (the writer's entry wrote zeros; the whole arrives with q and name.addr set).
  Then the outer loop (block 19) at q + %(K)d and m or m + 1, its exits to block 46 by H46. -/
theorem w15R %(sig)s (ht0 : 0 ≤ t) (htm : t ≤ m) (hm0 : 0 ≤ m)
    (hmL : m ≤ (Ln : Int))
    %(h46)s :
    SRWl %(SP)s 15 rv ln t m p b15 b31 := by
  intro σ hσ
  have h60 : Ln ≤ 1152921504606846976 := hLn
  have H18 : ∀ m' : Int, t ≤ m' → m' ≤ (Ln : Int) → SRWl %(SP)s 18 rv ln t m' p b15 b31 := fun m' h1 h2 =>
    w18R %(FR)s rv ln t m' p b15 b31 ht0 (le61 (by omega))
      (w19R %(FR)s rv H46 _ ln (t + %(K)d) m' p b15 b31 rfl (by omega) (by omega) (by omega) h2)
  have H16 : SRWl %(SP)s 16 rv ln t m p b15 b31 :=
    w16R %(FR)s rv ln t m p b15 b31 hm0 hmL
      (fun h1 => w17R %(FR)s rv ln t m p b15 b31 hm0 (by omega) (H18 (m + 1) (by omega) (by omega)))
      (H18 m htm hmL)
  refine goRW 15 rfl rfl rfl ?_; vrunRSNJ WJ.FatWj_subst
  all_goals first
    | exact jRWn (H16 _ (by assumption)) rfl rfl
    | exact jRWn (H18 m htm hmL _ (by assumption)) rfl rfl
''' % dict(l18=hi['labels'][18], l15=hi['labels'][15], K=K, K1=K - 1, sig=sig, SP=SP, FR=FR, h46=h46)
    axioms = ['w43R', 'w45R', 'w44R', 'w40R', 'w34R', 'w33R', 'w29R', 'w24R', 'w23R', 'w19R', 'w18R', 'w15R']
    tail = '\nend\n\nend Brownfield.SRCWJ\n\n' + ''.join('#print axioms Brownfield.SRCWJ.%s\n' % a for a in axioms)
    green = hdr + pre + hand_top + '\n' + body + '\n' + hand_end + tail
    for a in axioms:
        if not re.search(r'^theorem %s\b' % a, green, re.M):
            refuse('no theorem %s in the port' % a)
    # the red: w22R whole, its successor's p slot named t where block 22 sets p := name.addr (m)
    w22 = [t for n, t in keep if n == 'f7R']
    if len(w22) != 1:
        refuse('no f7R in the cut')
    i22 = body.find('/-- Block 22 (')
    j22 = body.find('\n\n', i22)
    w22txt = body[i22:j22 if j22 >= 0 else len(body)]
    old = 'SRWl %s 23 rv ln\' t m m b15 b31' % SP
    if w22txt.count(old) != 1 or 'theorem w22R ' not in w22txt:
        refuse('the red\'s anchor is not unique in w22R')
    red22 = w22txt.replace(old, 'SRWl %s 23 rv ln\' t m t b15 b31' % SP).replace('theorem w22R ', 'theorem w22R_pt ')
    red = '''/-
  STATUS-vir row 801 stage S3b (PREDICTIONS-CARES-WHOLE-X86-S3B): the RED, GENERATED by tools/mk_cares_whole_s3b.py: w22R's
  text whole, ONE change: its successor's p slot named t (q's value), where block 22 sets p := name.addr (m). A slot-map mutant
  at a single-arm jump. Expected: ONE error, at the last `rfl` of the `exact` line.
-/
import Brownfield.S2B.SrcWj1

namespace Brownfield.SRCWJ.RT1
open VIRC VIRL1 VIRL2 Brownfield Brownfield.SR Brownfield.SRS Brownfield.SRN Brownfield.SRCWJ

section
variable (R : Finmap (fun _ : Int => Nat)) (name call bufp buflenp : Int) %s
    (Ln : Nat) (hf : R.lookup name = some Ln) (hLn : Ln ≤ 2 ^ 60)
include hf hLn

%s

end

end Brownfield.SRCWJ.RT1
''' % (fdecl, red22)
    for rel, text in (('Brownfield/S2B/SrcWj1.lean', green), ('attempts/SrcWj1Red.lean', red)):
        p = os.path.join(outdir, rel)
        os.makedirs(os.path.dirname(p), exist_ok=True)
        with open(p, 'x', encoding='utf-8') as f:
            f.write(text)
        extra = ''
        if rel.startswith('attempts/'):
            ls = text.split('\n')
            ex = [j for j, l in enumerate(ls) if 'exact jRWn (H23 ' in l]
            if len(ex) != 1:
                refuse('the red\'s exact line is not unique')
            extra = '; the red exact at line %d, its last rfl at column %d' % (ex[0] + 1, ls[ex[0]].rfind('rfl'))
        print('%s: %d lines, %d theorems%s' % (rel, text.count('\n'), len(re.findall(r'^theorem ', text, re.M)), extra))
    print('edits: %s' % ', '.join('%s %d' % kv for kv in counts.items()))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
