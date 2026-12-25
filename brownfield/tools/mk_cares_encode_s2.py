#!/usr/bin/env python3
"""mk_cares_encode_s2.py — STATUS-vir row 722 cares_encode stage 2 (PREDICTIONS-CARES-ENCODE-STATICS): StaticsEv, EnvEv,
TransferEv and the red attempts/StaticsEvMutL.lean, from this row's 1.12.0 writer files (StaticsFv, EnvFv, TransferFv), never
retyped.

usage: python3 -I tools/mk_cares_encode_s2.py [--dry-run DIR | --derive]     (any cwd; paths from this file's location)

Each file's header comment is replaced whole; then ordered (old, new, count) replacements, `w:` marking a whole-word rename; each
must occur EXACTLY `count` times when applied, or the tool refuses (rc 2) and writes nothing. --derive prints every measured count
and writes nothing. A residue check refuses any name of the 1.12.0 writer's left in the output. Outputs are opened 'x'.
The two writers share the shape (TWO caps, name first; NO parameters; a `bits 32` result; PostV's two regions). What differs is
the value's hypotheses: the 1.11.0 writer's L2 values take `hlab : labsLt (2 ^ 31) (bsR name fn z 0)` (each label's length is
below 2^31: len is an i32 here) where the 1.12.0 ones took `hz64`; the rooms are the same (z + 2, and the tight one).
"""
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
S2B = os.path.join(ROOT, 'Brownfield', 'S2B')

H_STATICS = """/-
  STATUS-vir row 722 cares_encode stage 2 (PREDICTIONS-CARES-ENCODE-STATICS WS1, WS2): the static premises of S2B's
  `compile_refines_noovf` for c-ares 1.11.0's VULNERABLE writer's typed term `eTyW` (stage 1), and its link to the term the L2
  proofs are about (`EV.eEv'`, stage 0b). This row's StaticsFv (the 1.12.0 writer), re-aimed by tools/mk_cares_encode_s2.py: NO
  parameters, TWO caps, Γ₀ = [CAP_name, CAP_q0] (name first). The proof text is StaticsFv's.
-/
"""
H_ENV = """/-
  STATUS-vir row 722 cares_encode stage 2 (PREDICTIONS-CARES-ENCODE-STATICS WS4): three of S2B `compile_refines_noovf`'s four
  semantic premises for the 1.11.0 writer's typed instance, as this row's EnvFv (tools/mk_cares_encode_s2.py). `EnvRel` is TWO
  `VRel.cap`s, by EnvCv's generic `envRel_cap2` (imported, not copied; name's cap first, Γ₀'s order); `Layout` and `MemRel` are
  the ported loader's (`loader_ok`). `SrcInRange` stays a hypothesis here (stage 3).
-/
"""
H_TRANSFER = """/-
  STATUS-vir row 722 cares_encode stage 2 (PREDICTIONS-CARES-ENCODE-STATICS WS3): the 1.11.0 writer's two L2 values (stage 0b,
  `EV.cares_p1_cv_value` and `EV.cares_p1_cv_value_tight` over `eEv'`) carried onto the TYPED instance that S2B's chain compiles,
  through S1, as this row's TransferFv (tools/mk_cares_encode_s2.py): a ⟶₂ `ret` of the typed instance is an IR `done` of its
  `lowerT` (`s1_refines`), which is `eEv'`'s `lowerT`, whose IR `done` is a ⟶₂ `ret` of `eEv'` (`s1_converse`). No ⟶₂ lemma is
  new. Partial correctness only.
-/
"""
VDOC_OLD = """/-- FS3: every ⟶₂ run of S2B's typed instance that returns, returns retC (enc s) as `bits 32` (s: name's bytes before its
  FIRST zero at z), with name unchanged and q0 holding (enc s).1 (fq beyond it). cares_fixed_cv_value's hypotheses: the zero
  at z inside name's region, no zero before it (NoZ), z < 2^64, and a room of z + 2 (the size function's return; the room
  row 709's `cares_versions` and item 5 compose). -/"""
VDOC_NEW = """/-- WS3: every ⟶₂ run of S2B's typed instance that returns, returns retC (enc s) as `bits 32` (s: name's bytes before its
  FIRST zero at z), with name unchanged and q0 holding (enc s).1 (fq beyond it). cares_p1_cv_value's hypotheses: the zero at
  z inside name's region, no zero before it (NoZ), every label shorter than 2^31 (labsLt), and a room of z + 2. -/"""
TDOC_OLD = """/-- FS3 (tight): the same value and post from cares_fixed_cv_value_tight's TIGHT room, |(enc s).1| ≤ Lq, in place of
  z + 2. -/"""
TDOC_NEW = """/-- WS3 (tight): the same value and post from cares_p1_cv_value_tight's TIGHT room, |(enc s).1| ≤ Lq, in place of
  z + 2 (the room row 709's `cares_versions` gives this writer: cntK, the VULNERABLE count, is NOT always z + 2). -/"""
LAB = 'labsLt (2 ^ 31) (bsR name fn z 0)'

# (source, output, header, [(old, new, count)]) — counts DERIVED by --derive, never typed from belief
FILES = [
    ('StaticsFv', 'StaticsEv', H_STATICS, [
        ('import Brownfield.S2B.TypedFv', 'import Brownfield.S2B.TypedEv', 1),
        ('import Brownfield.GreenCaresFixedCv', 'import Brownfield.GreenCaresEncCv', 1),
        ('w:Γe', 'Γw', 2), ('w:eTyE', 'eTyW', 3),
        ("FV.eFv' q0 name", "EV.eEv' q0 name", 1),
        ("the L2 proofs' `eFv'` differ", "the L2 proofs' `eEv'` differ", 1),
        ('/-- FS', '/-- WS', 4),
        ('w:fv_ok2', 'wv_ok2', 1), ('w:fv_hT', 'wv_hT', 1), ('w:fv_good', 'wv_good', 1), ('w:fv_hlen', 'wv_hlen', 1),
        ('w:fv_link', 'wv_link', 1),
    ] + [('#print axioms Brownfield.S2BS.fv_' + n, '#print axioms Brownfield.S2BS.wv_' + n, 1)
         for n in ('ok2', 'hT', 'good', 'hlen', 'link')]),
    ('EnvFv', 'EnvEv', H_ENV, [
        ('import Brownfield.S2B.StaticsFv', 'import Brownfield.S2B.StaticsEv', 1),
        ("the writer's S2B instance", "the 1.11.0 writer's S2B instance", 1),
        ('w:Γe', 'Γw', 4), ('w:eTyE', 'eTyW', 6), ('w:fvTr', 'wvTr', 2),
        ('w:fv_compile_noovf', 'wv_compile_noovf', 2), ('w:fv_typedB', 'wv_typedB', 1), ('w:fv_wfB', 'wv_wfB', 1),
        ('w:fv_fnOk', 'wv_fnOk', 1), ('w:fv_ok2', 'wv_ok2', 1), ('w:fv_hT', 'wv_hT', 1),
        ('(fv_hlen name q0) (fv_good name q0)', '(wv_hlen name q0) (wv_good name q0)', 1),
        ('#print axioms Brownfield.S2BE.fv_compile_noovf', '#print axioms Brownfield.S2BE.wv_compile_noovf', 1),
    ]),
    ('TransferFv', 'TransferEv', H_TRANSFER, [
        ('import Brownfield.S2B.StaticsFv', 'import Brownfield.S2B.StaticsEv', 1),
        ('import Brownfield.GreenCaresFixedCvVT', 'import Brownfield.GreenCaresEncCvVT', 1),
        ('open Brownfield.CS (bv32 enc retC)\n', 'open Brownfield.CS (bv32 enc retC)\nopen Brownfield.CP (labsLt)\n', 1),
        ("/-- FS3: the typed instance and `eFv'` have", "/-- WS3: the typed instance and `eEv'` have", 1),
        (VDOC_OLD, VDOC_NEW, 1),
        (TDOC_OLD, TDOC_NEW, 1),
        ("FV.eFv' q0 name", "EV.eEv' q0 name", 2),
        ('    (hz64 : z < 2 ^ 64) (hroom : z + 2 ≤ (Lq : Int))\n', '    (hlab : %s) (hroom : z + 2 ≤ (Lq : Int))\n' % LAB, 1),
        ('    (hz64 : z < 2 ^ 64) (hOutL :', '    (hlab : %s) (hOutL :' % LAB, 1),
        ('FV.cares_fixed_cv_value q0 name z Lq Ln fq fn hz0 hzL hzero hnz hz64 hroom',
         'EV.cares_p1_cv_value q0 name z Lq Ln fq fn hz0 hzL hzero hnz hlab hroom', 1),
        ('FV.cares_fixed_cv_value_tight q0 name z Lq Ln fq fn hz0 hzL hzero hnz hz64 hOutL',
         'EV.cares_p1_cv_value_tight q0 name z Lq Ln fq fn hz0 hzL hzero hnz hlab hOutL', 1),
        ('w:eTyE', 'eTyW', 4),
        ('w:fv_lowerT_link', 'wv_lowerT_link', 3), ('w:fv_frag_typed', 'wv_frag_typed', 3),
        ("w:fv_frag_eFv'", "wv_frag_eEv'", 3),
        ('w:fv_value_typed', 'wv_value_typed', 1), ('w:fv_value_typed_tight', 'wv_value_typed_tight', 1),
    ] + [('#print axioms Brownfield.S2BS.' + a + '\n', '#print axioms Brownfield.S2BS.' + b + '\n', 1) for a, b in (
        ('fv_lowerT_link', 'wv_lowerT_link'), ('fv_frag_typed', 'wv_frag_typed'), ("fv_frag_eFv'", "wv_frag_eEv'"),
        ('fv_value_typed', 'wv_value_typed'), ('fv_value_typed_tight', 'wv_value_typed_tight'))]),
]
# `2 ^ 64` is NOT a residue: StaticsFv's table bound (`fv_hT`) carries it legitimately
RESIDUE = [r'FV\.', 'eFv', 'eTyE', 'fvTr', 'Γe', r'\bFS\d', r'\bfv_', 'cares_fixed', 'hz64', r'z < 2 \^ 64', 'GreenCaresFixed']
RED_OLD = "raiseT (lowerT (instL 0 [.const (.cap name), .const (.cap q0)] eTyW)) = EV.eEv' q0 name := rfl"
RED_NEW = "raiseT (lowerT (instL 0 [.const (.cap q0), .const (.cap name)] eTyW)) = EV.eEv' q0 name := rfl"


def word(name):
    return r"(?<![A-Za-z0-9_'.])%s(?![A-Za-z0-9_'!?])" % re.escape(name)


def apply(tag, s, reps, derive, bad):
    for old, new, cnt in reps:
        if old.startswith('w:'):
            n = len(re.findall(word(old[2:]), s))
            s = re.sub(word(old[2:]), lambda _m, new=new: new, s)
        else:
            n = s.count(old)
            s = s.replace(old, new)
        if derive:
            print('%s %-40r measured %d typed %d%s' % (tag, old[:40], n, cnt, '' if n == cnt else '   <-- MISMATCH'))
        elif n != cnt:
            bad.append('%s: %r occurs %d times, not %d' % (tag, old[:50], n, cnt))
    return s


def build(derive):
    outs, bad = {}, []
    for src, dst, hdr, reps in FILES:
        s = open(os.path.join(S2B, src + '.lean'), encoding='utf-8').read()
        m = re.match(r'/-\n.*?\n-/\n', s, re.S)
        if not m:
            bad.append('%s: no header block' % src)
            continue
        s = apply(src, hdr + s[m.end():], reps, derive, bad)
        left = [r for r in RESIDUE if re.search(r, s)]
        if left:
            bad.append('%s: residue %s' % (dst, left))
        outs[dst] = s
    return outs, bad


def main(argv):
    derive = '--derive' in argv
    outs, bad = build(derive)
    if derive:
        print('residue/header problems: %s' % (bad or 'none'))
        return 0
    if bad:
        print('mk_cares_encode_s2: REFUSED, ' + '; '.join(bad), file=sys.stderr)
        return 2
    lines = outs['StaticsEv'].split('\n')
    hits = [i for i, l in enumerate(lines) if RED_OLD in l]
    if len(hits) != 1:
        print('mk_cares_encode_s2: REFUSED, the wv_link line occurs %d times' % len(hits), file=sys.stderr)
        return 2
    red = list(lines)
    red[hits[0]] = red[hits[0]].replace(RED_OLD, RED_NEW)
    d = argv[argv.index('--dry-run') + 1] if '--dry-run' in argv else None
    targets = [(os.path.join(d, n + '.lean') if d else os.path.join(S2B, n + '.lean'), t) for n, t in outs.items()]
    targets.append((os.path.join(d, 'StaticsEvMutL.lean') if d else os.path.join(ROOT, 'attempts', 'StaticsEvMutL.lean'),
                    '\n'.join(red)))
    for p, t in targets:
        with open(p, 'x', encoding='utf-8') as f:
            f.write(t)
        print('wrote %s (%d lines, %d B)' % (os.path.relpath(p, ROOT) if not d else p, t.count('\n'), len(t.encode('utf-8'))))
    print('the red: line :%d changed; its rfl at :%d:%d' % (hits[0] + 1, hits[0] + 1, red[hits[0]].rindex('rfl')))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
