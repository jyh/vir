#!/usr/bin/env python3
"""mk_cares_encode_fixed_x86.py — STATUS-vir row 722 cares_encode_fixed stage 4 (PREDICTIONS-CARES-ENCODE-FIXED-X86):
Brownfield/S2B/X86Fv.lean and the red attempts/X86FvMutV.lean, from this row's cares_count file (X86Kv), never retyped.

usage: python3 -I tools/mk_cares_encode_fixed_x86.py [--dry-run DIR | --derive]     (any cwd; paths from this file's location)

The header comment (the first `/- … -/` block) is replaced whole; then ordered (old, new, count) replacements, `w:` marking a
whole-word rename; each must occur EXACTLY `count` times when applied, or the tool refuses (rc 2) and writes nothing. --derive
prints every measured count (ignoring the expected ones) and writes nothing. A residue check refuses any name of cares_count's
left in the output. Outputs are opened 'x' (they must not exist); --dry-run DIR writes into DIR instead.
The two terms share NO parameters and a `bits 32` result. The writer adds q0's cap (Γ₀ = [CAP_name, CAP_q0], name first): one
more lookup (hqR), q0's two loader words, `envRel_cap2`, and two-cap static lemmas, as row 705's X86Up. Its value is stage 2's
`fv_value_typed` (the z + 2 room, the one item 5 composes), and the no-fault half is that SAME value triple's safety half (X86Kv's
and X86Up's shape). The source-range premise is stage 3's `fv_srcInRange_typed`, at Placed's bound on name's region only.
The red is X86Fv with ONE line deleted (the value rewrite by fv_value_typed), as X86Kv's.
"""
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
S2B = os.path.join(ROOT, 'Brownfield', 'S2B')

HDR = """/-
  STATUS-vir row 722 cares_encode_fixed stage 4 (PREDICTIONS-CARES-ENCODE-FIXED-X86 EX1–EX3): c-ares 1.12.0's writer's VALUE
  through the x86 edge, by G (`S3.B.G.compile_x86_noovf`) at its instance. This row's X86Kv (the count function), re-aimed by
  tools/mk_cares_encode_fixed_x86.py with row 705's two-cap shape (X86Up); X86Kv is not edited:
  - `fv_noFaultPV`: S3's NoFaultP for the typed instance from the cap-var VALUE triple's safety half over eFv' (X86Kv's text, the
    triple changed);
  - `cares_fixed_x86_value`: ONE application of G and ONE rewrite by stage 2's value (`fv_value_typed`, the z + 2 room), with TWO
    caps (`envRel_cap2`, name's first) and NO range hypotheses (the term has no parameters): the compiled code does not fault and
    returns retC (enc s), s being name's bytes before its first zero.
-/
"""
NF_DOC_OLD = """/-- S3's NoFaultP for cares_count's typed instance, from the cap-var VALUE triple's safety half over eKv' (the size
    function's text, the triple changed). -/"""
NF_DOC_NEW = """/-- S3's NoFaultP for the writer's typed instance, from the cap-var VALUE triple's safety half over eFv' (X86Kv's text,
    the triple changed). -/"""
X_DOC_OLD = """/-- **cares_count_x86_value.** Every terminating source run of cares_count's typed instance is matched, at some x86 step
    count, by an x86 state R3-related to a word run that ends `done` with words VRel-related to cntK (the VULNERABLE count,
    `bits 32`), or by a resource exit, when name's first zero byte is at z inside its region and cntK < 2^31. From G at the
    instance and ONE rewrite by kv_value_typed. -/"""
X_DOC_NEW = """/-- **cares_fixed_x86_value.** Every terminating source run of c-ares 1.12.0's writer's typed instance is matched, at some
    x86 step count, by an x86 state R3-related to a word run that ends `done` with words VRel-related to retC (enc s) (`bits 32`;
    s is name's bytes before its first zero), or by a resource exit, when name's first zero byte is at z inside its region,
    z < 2^64, and q0's region has room for z + 2 bytes (the size function's return). From G at the instance and ONE rewrite by
    fv_value_typed. -/"""
ONE = '[.const (.cap name)]'
TWO = '[.const (.cap name), .const (.cap q0)]'

# [(old, new, count)] — counts DERIVED by --derive, never typed from belief
REPS = [
    ('import Brownfield.S2B.EnvKv', 'import Brownfield.S2B.EnvFv', 1),
    ('import Brownfield.S2B.SrcTypedKv', 'import Brownfield.S2B.SrcTypedFv', 1),
    ('import Brownfield.S2B.TransferKv', 'import Brownfield.S2B.TransferFv', 1),
    ('open Brownfield.CK (cntK)\n', 'open Brownfield.SU (bsR put)\nopen Brownfield.CS (bv32 enc retC)\n', 1),
    (NF_DOC_OLD, NF_DOC_NEW, 1),
    (X_DOC_OLD, X_DOC_NEW, 1),
    ('(name z : Int) (Ln : Nat) (fn : Int → Int)', '(q0 name z : Int) (Lq Ln : Nat) (fq fn : Int → Int)', 2),
    ('    (hK : cntK name fn z < 2 ^ 31)\n', '    (hz64 : z < 2 ^ 64) (hroom : z + 2 ≤ (Lq : Int))\n', 2),
    ('(hP : RegionAt name Ln fn σ)', '(hP : (RegionAt name Ln fn ∗ RegionAt q0 Lq fq) σ)', 2),
    (ONE, TWO, 3),
    ('KV.cares_count_cv_value name z Ln fn hz0 hzL hzero hnz hK',
     'FV.cares_fixed_cv_value q0 name z Lq Ln fq fn hz0 hzL hzero hnz hz64 hroom', 1),
    ("s1_nostick (KV.eKv' name) (kv_frag_eKv' name)", "s1_nostick (FV.eFv' q0 name) (fv_frag_eFv' name q0)", 1),
    ('rw [← kv_lowerT_link name] at hns', 'rw [← fv_lowerT_link name q0] at hns', 1),
    ('(kv_frag_typed name)', '(fv_frag_typed name q0)', 2),
    ('(hnR : (σ ⊎ σf).R.lookup name = some Ln)',
     '(hnR : (σ ⊎ σf).R.lookup name = some Ln) (hqR : (σ ⊎ σf).R.lookup q0 = some Lq)', 1),
    ('(hD : S3.DriverCall Ly [scaleLay name, BitVec.ofNat 64 Ln] (scaleMem',
     '(hD : S3.DriverCall Ly [scaleLay name, BitVec.ofNat 64 Ln, scaleLay q0, BitVec.ofNat 64 Lq] (scaleMem', 1),
    ('[scaleLay name, BitVec.ofNat 64 Ln] [], scaleMem (σ ⊎ σf)) Wr ∧',
     '[scaleLay name, BitVec.ofNat 64 Ln, scaleLay q0, BitVec.ofNat 64 Lq] [],\n              scaleMem (σ ⊎ σf)) Wr ∧', 1),
    ('[true]', '[true, true]', 1),
    ('(kv_hlen name) (kv_good name)', '(fv_hlen name q0) (fv_good name q0)', 1),
    ('(envRel_cap1 hnR)', '(envRel_cap2 hnR hqR)', 1),
    ('(kv_noFaultPV name z Ln fn hz0 hzL hzero hnz hK σ σf hP hd hw)',
     '(fv_noFaultPV q0 name z Lq Ln fq fn hz0 hzL hzero hnz hz64 hroom σ σf hP hd hw)', 1),
    ('kv_srcInRange_typed name Ln', 'fv_srcInRange_typed name q0 Ln', 1),
    ('kv_value_typed name z Ln fn hz0 hzL hzero hnz hK', 'fv_value_typed q0 name z Lq Ln fq fn hz0 hzL hzero hnz hz64 hroom', 1),
    ('valOf (.const (.bits .w32 (BitVec.ofNat 32 (cntK name fn z))) : Atom₂)', 'valOf (bv32 (retC (enc (bsR name fn z 0))))', 1),
    ('w:eTyK', 'eTyE', 14), ('w:Γk', 'Γe', 12), ('w:kvTr', 'fvTr', 2),
    ('w:kv_noFaultPV', 'fv_noFaultPV', 1), ('w:cares_count_x86_value', 'cares_fixed_x86_value', 1),
    ('w:kv_typedB', 'fv_typedB', 1), ('w:kv_wfB', 'fv_wfB', 1), ('w:kv_fnOk', 'fv_fnOk', 1), ('w:kv_ok2', 'fv_ok2', 1),
    ('w:kv_hT', 'fv_hT', 1),
    ('#print axioms Brownfield.S2BX.kv_noFaultPV', '#print axioms Brownfield.S2BX.fv_noFaultPV', 1),
    ('#print axioms Brownfield.S2BX.cares_count_x86_value', '#print axioms Brownfield.S2BX.cares_fixed_x86_value', 1),
    ('#stmt_id S3.B.G.compile_x86_noovf Brownfield.S2BX.cares_count_x86_value',
     '#stmt_id S3.B.G.compile_x86_noovf Brownfield.S2BX.cares_fixed_x86_value', 1),
]
RESIDUE = [r'KV\.', 'eKv', 'eTyK', 'kvTr', 'Γk', r'\bkv_', 'cntK', 'cares_count', 'envRel_cap1', r'hK\b', r'\[true\]',
           'VULNERABLE', 'CK']
RED_LINE = ("  rw [(fv_value_typed q0 name z Lq Ln fq fn hz0 hzL hzero hnz hz64 hroom σ σf hP hd hw a w σ' hs hwv).1] at h")


def word(name):
    return r"(?<![A-Za-z0-9_'.])%s(?![A-Za-z0-9_'!?])" % re.escape(name)


def build(derive):
    bad = []
    s = open(os.path.join(S2B, 'X86Kv.lean'), encoding='utf-8').read()
    m = re.match(r'/-\n.*?\n-/\n', s, re.S)
    if not m:
        return None, ['X86Kv: no header block']
    s = HDR + s[m.end():]
    for old, new, cnt in REPS:
        if old.startswith('w:'):
            n = len(re.findall(word(old[2:]), s))
            s = re.sub(word(old[2:]), lambda _m, new=new: new, s)
        else:
            n = s.count(old)
            s = s.replace(old, new)
        if derive:
            print('%-44r measured %d typed %d%s' % (old[:44], n, cnt, '' if n == cnt else '   <-- MISMATCH'))
        elif n != cnt:
            bad.append('%r occurs %d times, not %d' % (old[:50], n, cnt))
    left = [r for r in RESIDUE if re.search(r, s)]
    if left:
        bad.append('X86Fv: residue %s' % left)
    return s, bad


def main(argv):
    derive = '--derive' in argv
    out, bad = build(derive)
    if derive:
        print('residue/header problems: %s' % (bad or 'none'))
        return 0
    if bad:
        print('mk_cares_encode_fixed_x86: REFUSED, ' + '; '.join(bad), file=sys.stderr)
        return 2
    lines = out.split('\n')
    hits = [i for i, l in enumerate(lines) if l == RED_LINE]
    if len(hits) != 1:
        print('mk_cares_encode_fixed_x86: REFUSED, the value rewrite occurs on %d lines' % len(hits), file=sys.stderr)
        return 2
    red = list(lines)
    del red[hits[0]]
    e = [i for i, l in enumerate(red) if l == '  exact ⟨mm, h⟩']
    if len(e) != 1:
        print('mk_cares_encode_fixed_x86: REFUSED, the final exact occurs on %d lines' % len(e), file=sys.stderr)
        return 2
    d = argv[argv.index('--dry-run') + 1] if '--dry-run' in argv else None
    targets = [(os.path.join(d, 'X86Fv.lean') if d else os.path.join(S2B, 'X86Fv.lean'), out),
               (os.path.join(d, 'X86FvMutV.lean') if d else os.path.join(ROOT, 'attempts', 'X86FvMutV.lean'), '\n'.join(red))]
    for p, t in targets:
        with open(p, 'x', encoding='utf-8') as f:
            f.write(t)
        print('wrote %s (%d lines, %d B)' % (os.path.relpath(p, ROOT) if not d else p, t.count('\n'), len(t.encode('utf-8'))))
    print('the red: deleted line :%d; the final exact is then at :%d, its h at :%d:%d' % (
        hits[0] + 1, e[0] + 1, e[0] + 1, red[e[0]].index('h⟩')))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
