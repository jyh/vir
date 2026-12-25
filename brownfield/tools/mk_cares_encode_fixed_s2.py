#!/usr/bin/env python3
"""mk_cares_encode_fixed_s2.py — STATUS-vir row 722 cares_encode_fixed stage 2 (PREDICTIONS-CARES-ENCODE-FIXED-STATICS):
StaticsFv, EnvFv, TransferFv and the red attempts/StaticsFvMutL.lean, from this row's cares_count files (StaticsKv, EnvKv,
TransferKv), never retyped.

usage: python3 -I tools/mk_cares_encode_fixed_s2.py [--dry-run DIR | --derive]     (any cwd; paths from this file's location)

Each file's header comment (its first `/- … -/` block) is replaced whole; then ordered (old, new, count) replacements, `w:` marking
a whole-word rename; each must occur EXACTLY `count` times when applied, or the tool refuses (rc 2) and writes nothing. --derive
prints every measured count (ignoring the expected ones) and writes nothing. A residue check refuses any name of cares_count's
left in the output. Outputs are opened 'x' (they must not exist); --dry-run DIR writes into DIR instead.

The two terms share: NO parameters, a `bits 32` result. They differ in: TWO caps (Γ₀ = [CAP_name, CAP_q0], name FIRST, as
`FV.eFv' q0 name` substitutes name first), so every one-cap list gains q0's cap, `envRel_cap1` becomes EnvCv's `envRel_cap2`,
the loader gets q0's two words; and the value: the writer's post holds TWO regions (q0's rewritten by `put`), PostV's shape,
which row 705's TransferUp already destructures with the SAME proof text as TransferKv.
The writer has TWO L2 values (GreenCaresFixedCvV2/-VT): `cares_fixed_cv_value` (room z + 2 ≤ Lq, the size function's return,
the one row 709's `cares_versions` and PRICE-CARES-ITEM5-X86 compose) and `cares_fixed_cv_value_tight` (room |(enc s).1| ≤ Lq).
Both are transferred: `fv_value_typed` from the first, and `fv_value_typed_tight` as a COPY of the generated `fv_value_typed`
block under three counted replacements (its docstring, its room hypothesis, the call).
"""
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
S2B = os.path.join(ROOT, 'Brownfield', 'S2B')

H_STATICS = """/-
  STATUS-vir row 722 cares_encode_fixed stage 2 (PREDICTIONS-CARES-ENCODE-FIXED-STATICS FS1, FS2): the static premises of S2B's
  `compile_refines_noovf` for c-ares 1.12.0's writer's typed term `eTyE` (stage 1), and its link to the term the L2 proofs are
  about (`FV.eFv'`, stage 0b). This row's StaticsKv, re-aimed by tools/mk_cares_encode_fixed_s2.py: NO parameters, TWO caps,
  Γ₀ = [CAP_name, CAP_q0] (name first). The proof text is StaticsKv's, with p1's two-cap `rcases`.
-/
"""
H_ENV = """/-
  STATUS-vir row 722 cares_encode_fixed stage 2 (PREDICTIONS-CARES-ENCODE-FIXED-STATICS FS4): three of S2B
  `compile_refines_noovf`'s four semantic premises for the writer's typed instance, as this row's EnvKv
  (tools/mk_cares_encode_fixed_s2.py). `EnvRel` is TWO `VRel.cap`s, by EnvCv's generic `envRel_cap2` (imported, not copied;
  name's cap first, Γ₀'s order); `Layout` and `MemRel` are the ported loader's (`loader_ok`). `SrcInRange` stays a hypothesis
  here (stage 3).
-/
"""
H_TRANSFER = """/-
  STATUS-vir row 722 cares_encode_fixed stage 2 (PREDICTIONS-CARES-ENCODE-FIXED-STATICS FS3): the writer's two L2 values (stage
  0b, `FV.cares_fixed_cv_value` and `FV.cares_fixed_cv_value_tight` over `eFv'`) carried onto the TYPED instance that S2B's chain
  compiles, through S1, as this row's TransferKv (tools/mk_cares_encode_fixed_s2.py): a ⟶₂ `ret` of the typed instance is an IR
  `done` of its `lowerT` (`s1_refines`), which is `eFv'`'s `lowerT`, whose IR `done` is a ⟶₂ `ret` of `eFv'` (`s1_converse`).
  No ⟶₂ lemma is new. Partial correctness only.
-/
"""
VDOC_OLD = """/-- KS3: every ⟶₂ run of S2B's typed instance that returns, returns cntK (the VULNERABLE count of name's bytes before its
  FIRST zero at z) as `bits 32`, with the region unchanged. cares_count_cv_value's hypotheses: the zero at z inside the region,
  no zero before it (NoZ), and cntK < 2^31. -/"""
VDOC_NEW = """/-- FS3: every ⟶₂ run of S2B's typed instance that returns, returns retC (enc s) as `bits 32` (s: name's bytes before its
  FIRST zero at z), with name unchanged and q0 holding (enc s).1 (fq beyond it). cares_fixed_cv_value's hypotheses: the zero
  at z inside name's region, no zero before it (NoZ), z < 2^64, and a room of z + 2 (the size function's return; the room
  row 709's `cares_versions` and item 5 compose). -/"""
TDOC_NEW = """/-- FS3 (tight): the same value and post from cares_fixed_cv_value_tight's TIGHT room, |(enc s).1| ≤ Lq, in place of
  z + 2. -/"""

ONE = '[.const (.cap name)]'
TWO = '[.const (.cap name), .const (.cap q0)]'

# (source, output, header, [(old, new, count)]) — counts DERIVED by --derive, never typed from belief
FILES = [
    ('StaticsKv', 'StaticsFv', H_STATICS, [
        ('import Brownfield.S2B.TypedKv', 'import Brownfield.S2B.TypedFv', 1),
        ('import Brownfield.GreenCaresCountCvV', 'import Brownfield.GreenCaresFixedCv', 1),
        ('w:Γk', 'Γe', 2), ('w:eTyK', 'eTyE', 3),
        ("KV.eKv' name", "FV.eFv' q0 name", 1),
        ("the L2 proofs' `eKv'` differ", "the L2 proofs' `eFv'` differ", 1),
        ('/-- KS', '/-- FS', 4),
        ("/-- FS2: the one cap is a good value, for Γ₀'s one slot. -/",
         "/-- FS2: the two caps are good values, one per Γ₀ slot, in Γ₀'s order (name first). -/", 1),
        ('(name : Int)', '(name q0 : Int)', 3),
        (ONE, TWO, 3),
        ('  rcases hw with rfl <;>', '  rcases hw with rfl | rfl <;>', 1),
        ('w:kv_ok2', 'fv_ok2', 1), ('w:kv_hT', 'fv_hT', 1), ('w:kv_good', 'fv_good', 1), ('w:kv_hlen', 'fv_hlen', 1),
        ('w:kv_link', 'fv_link', 1),
    ] + [('#print axioms Brownfield.S2BS.kv_' + n, '#print axioms Brownfield.S2BS.fv_' + n, 1)
         for n in ('ok2', 'hT', 'good', 'hlen', 'link')]),
    ('EnvKv', 'EnvFv', H_ENV, [
        ('import Brownfield.S2B.EnvAv', 'import Brownfield.S2B.EnvCv', 1),
        ('import Brownfield.S2B.StaticsKv', 'import Brownfield.S2B.StaticsFv', 1),
        ("cares_count's S2B instance", "the writer's S2B instance", 1),
        ("`EnvRel` is `envRel_cap1` (name's cap)", "`EnvRel` is `envRel_cap2` (name's first)", 1),
        ('(name : Int) (Ln : Nat)', '(name q0 : Int) (Ln Lq : Nat)', 1),
        ('(hb : σ.R.lookup name = some Ln)', '(hb : σ.R.lookup name = some Ln) (hq : σ.R.lookup q0 = some Lq)', 1),
        ('[scaleLay name, BitVec.ofNat 64 Ln] [], scaleMem σ)',
         '[scaleLay name, BitVec.ofNat 64 Ln, scaleLay q0, BitVec.ofNat 64 Lq] [],\n            scaleMem σ)', 1),
        ('[true]', '[true, true]', 1),
        (ONE, TWO, 3),
        ('(kv_hlen name) (kv_good name)', '(fv_hlen name q0) (fv_good name q0)', 1),
        ('envRel_cap1 hb', 'envRel_cap2 hb hq', 1),
        ('w:Γk', 'Γe', 4), ('w:eTyK', 'eTyE', 6), ('w:kvTr', 'fvTr', 2),
        ('w:kv_compile_noovf', 'fv_compile_noovf', 2), ('w:kv_typedB', 'fv_typedB', 1), ('w:kv_wfB', 'fv_wfB', 1),
        ('w:kv_fnOk', 'fv_fnOk', 1), ('w:kv_ok2', 'fv_ok2', 1), ('w:kv_hT', 'fv_hT', 1),
        ('#print axioms Brownfield.S2BE.kv_compile_noovf', '#print axioms Brownfield.S2BE.fv_compile_noovf', 1),
    ]),
    ('TransferKv', 'TransferFv', H_TRANSFER, [
        ('import Brownfield.S2B.StaticsKv', 'import Brownfield.S2B.StaticsFv', 1),
        ('import Brownfield.GreenCaresCountCvV', 'import Brownfield.GreenCaresFixedCvVT', 1),
        ('open Brownfield.CK (cntK)\n', 'open Brownfield.SU (bsR put)\nopen Brownfield.CS (bv32 enc retC)\n', 1),
        ("/-- KS3: the typed instance and `eKv'` have", "/-- FS3: the typed instance and `eFv'` have", 1),
        (VDOC_OLD, VDOC_NEW, 1),
        ('(name : Int)', '(name q0 : Int)', 3),
        ('(name z : Int) (Ln : Nat) (fn : Int → Int)', '(q0 name z : Int) (Lq Ln : Nat) (fq fn : Int → Int)', 1),
        ('    (hK : cntK name fn z < 2 ^ 31)\n', '    (hz64 : z < 2 ^ 64) (hroom : z + 2 ≤ (Lq : Int))\n', 1),
        ('(hP : RegionAt name Ln fn σ)', '(hP : (RegionAt name Ln fn ∗ RegionAt q0 Lq fq) σ)', 1),
        (ONE, TWO, 3),
        ('valOf (.const (.bits .w32 (BitVec.ofNat 32 (cntK name fn z))) : Atom₂)', 'valOf (bv32 (retC (enc (bsR name fn z 0))))', 1),
        ("σ' = σq ⊎ σf ∧ RegionAt name Ln fn σq",
         "σ' = σq ⊎ σf ∧\n        (RegionAt name Ln fn ∗ RegionAt q0 Lq (put q0 (enc (bsR name fn z 0)).1 fq)) σq", 1),
        ("KV.eKv' name", "FV.eFv' q0 name", 2),
        ('KV.cares_count_cv_value name z Ln fn hz0 hzL hzero hnz hK',
         'FV.cares_fixed_cv_value q0 name z Lq Ln fq fn hz0 hzL hzero hnz hz64 hroom', 1),
        ('w:eTyK', 'eTyE', 3),
        ('w:kv_lowerT_link', 'fv_lowerT_link', 2), ('w:kv_frag_typed', 'fv_frag_typed', 2), ("w:kv_frag_eKv'", "fv_frag_eFv'", 2),
        ('(fv_frag_typed name)', '(fv_frag_typed name q0)', 1), ("(fv_frag_eFv' name)", "(fv_frag_eFv' name q0)", 1),
        ('w:kv_value_typed', 'fv_value_typed', 1),
    ] + [('#print axioms Brownfield.S2BS.' + a, '#print axioms Brownfield.S2BS.' + b, 1) for a, b in (
        ('kv_lowerT_link', 'fv_lowerT_link'), ('kv_frag_typed', 'fv_frag_typed'), ("kv_frag_eKv'", "fv_frag_eFv'"),
        ('kv_value_typed', 'fv_value_typed'))]),
]
# the tight copy: the generated fv_value_typed block (its docstring to the blank line before `end`), under these
TIGHT = [
    (VDOC_NEW, TDOC_NEW, 1),
    ('theorem fv_value_typed ', 'theorem fv_value_typed_tight ', 1),
    ('(hroom : z + 2 ≤ (Lq : Int))', '(hOutL : ((enc (bsR name fn z 0)).1.length : Int) ≤ Lq)', 1),
    ('FV.cares_fixed_cv_value q0 name z Lq Ln fq fn hz0 hzL hzero hnz hz64 hroom',
     'FV.cares_fixed_cv_value_tight q0 name z Lq Ln fq fn hz0 hzL hzero hnz hz64 hOutL', 1),
]
PRINT_V = '#print axioms Brownfield.S2BS.fv_value_typed\n'
PRINT_T = '#print axioms Brownfield.S2BS.fv_value_typed_tight\n'
RESIDUE = [r'KV\.', 'eKv', 'eTyK', 'kvTr', 'Γk', r'\bKS\d', r'\bkv_', 'cntK', 'cares_count', 'envRel_cap1', 'EnvAv',
           r'hK\b', r'\[true\]', 'VULNERABLE']
# the red: StaticsFv with fv_link's two caps SWAPPED (q0 first): the order is this stage's new claim
RED_OLD = "raiseT (lowerT (instL 0 [.const (.cap name), .const (.cap q0)] eTyE)) = FV.eFv' q0 name := rfl"
RED_NEW = "raiseT (lowerT (instL 0 [.const (.cap q0), .const (.cap name)] eTyE)) = FV.eFv' q0 name := rfl"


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
        if dst == 'TransferFv':
            i = s.find(VDOC_NEW)
            j = s.find('\nend Brownfield.S2BS\n')
            if i < 0 or j < i or s.count(PRINT_V) != 1:
                bad.append('TransferFv: the fv_value_typed block or its #print line not found once')
            else:
                blk = s[i:j + 1]
                tight = apply('tight', blk, TIGHT, derive, bad)
                s = s[:j + 1] + tight + s[j + 1:]
                s = s.replace(PRINT_V, PRINT_V + PRINT_T)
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
        print('mk_cares_encode_fixed_s2: REFUSED, ' + '; '.join(bad), file=sys.stderr)
        return 2
    lines = outs['StaticsFv'].split('\n')
    hits = [i for i, l in enumerate(lines) if RED_OLD in l]
    if len(hits) != 1:
        print('mk_cares_encode_fixed_s2: REFUSED, the fv_link line occurs %d times' % len(hits), file=sys.stderr)
        return 2
    red = list(lines)
    red[hits[0]] = red[hits[0]].replace(RED_OLD, RED_NEW)
    d = argv[argv.index('--dry-run') + 1] if '--dry-run' in argv else None
    targets = [(os.path.join(d, n + '.lean') if d else os.path.join(S2B, n + '.lean'), t) for n, t in outs.items()]
    targets.append((os.path.join(d, 'StaticsFvMutL.lean') if d else os.path.join(ROOT, 'attempts', 'StaticsFvMutL.lean'),
                    '\n'.join(red)))
    for p, t in targets:
        with open(p, 'x', encoding='utf-8') as f:
            f.write(t)
        print('wrote %s (%d lines, %d B)' % (os.path.relpath(p, ROOT) if not d else p, t.count('\n'), len(t.encode('utf-8'))))
    print('the red: line :%d changed; its rfl at :%d:%d' % (hits[0] + 1, hits[0] + 1, red[hits[0]].rindex('rfl')))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
