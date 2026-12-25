#!/usr/bin/env python3
"""mk_cares_encode_x86.py — STATUS-vir row 722 cares_encode stage 4 (PREDICTIONS-CARES-ENCODE-X86): Brownfield/S2B/X86Ev.lean
and the red attempts/X86EvMutV.lean, from this row's 1.12.0 writer file (X86Fv), never retyped.

usage: python3 -I tools/mk_cares_encode_x86.py [--dry-run DIR | --derive]     (any cwd; paths from this file's location)

The header comment is replaced whole; then ordered (old, new, count) replacements, `w:` marking a whole-word rename; each must
occur EXACTLY `count` times, or the tool refuses (rc 2) and writes nothing. A residue check refuses any name of the 1.12.0
writer's left. Outputs are opened 'x'. The two writers share the shape; the 1.11.0 values take `hlab : labsLt (2 ^ 31) …` where
the 1.12.0 ones took `hz64` (stage 2). The red is X86Ev with ONE line deleted (the value rewrite by wv_value_typed), as X86Fv's.
"""
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
S2B = os.path.join(ROOT, 'Brownfield', 'S2B')
LAB = 'labsLt (2 ^ 31) (bsR name fn z 0)'

HDR = """/-
  STATUS-vir row 722 cares_encode stage 4 (PREDICTIONS-CARES-ENCODE-X86 WX1–WX3): c-ares 1.11.0's VULNERABLE writer's VALUE
  through the x86 edge, by G (`S3.B.G.compile_x86_noovf`) at its instance. This row's X86Fv (the 1.12.0 writer), re-aimed by
  tools/mk_cares_encode_x86.py; X86Fv is not edited:
  - `wv_noFaultPV`: S3's NoFaultP for the typed instance from the cap-var VALUE triple's safety half over eEv';
  - `cares_p1_x86_value`: ONE application of G and ONE rewrite by stage 2's value (`wv_value_typed`, the z + 2 room), with TWO
    caps (`envRel_cap2`, name's first) and NO range hypotheses: the compiled code does not fault and returns retC (enc s), under
    `hlab` (every label shorter than 2^31).
-/
"""
NF_DOC_OLD = """/-- S3's NoFaultP for the writer's typed instance, from the cap-var VALUE triple's safety half over eFv' (X86Kv's text,
    the triple changed). -/"""
NF_DOC_NEW = """/-- S3's NoFaultP for the 1.11.0 writer's typed instance, from the cap-var VALUE triple's safety half over eEv' (X86Fv's
    text, the triple changed). -/"""
X_DOC_OLD = """/-- **cares_fixed_x86_value.** Every terminating source run of c-ares 1.12.0's writer's typed instance is matched, at some
    x86 step count, by an x86 state R3-related to a word run that ends `done` with words VRel-related to retC (enc s) (`bits 32`;
    s is name's bytes before its first zero), or by a resource exit, when name's first zero byte is at z inside its region,
    z < 2^64, and q0's region has room for z + 2 bytes (the size function's return). From G at the instance and ONE rewrite by
    fv_value_typed. -/"""
X_DOC_NEW = """/-- **cares_p1_x86_value.** Every terminating source run of c-ares 1.11.0's VULNERABLE writer's typed instance is matched,
    at some x86 step count, by an x86 state R3-related to a word run that ends `done` with words VRel-related to retC (enc s)
    (`bits 32`; s is name's bytes before its first zero), or by a resource exit, when name's first zero byte is at z inside its
    region, every label is shorter than 2^31, and q0's region has room for z + 2 bytes. From G at the instance and ONE rewrite
    by wv_value_typed. -/"""

REPS = [
    ('import Brownfield.S2B.EnvFv', 'import Brownfield.S2B.EnvEv', 1),
    ('import Brownfield.S2B.SrcTypedFv', 'import Brownfield.S2B.SrcTypedEv', 1),
    ('import Brownfield.S2B.TransferFv', 'import Brownfield.S2B.TransferEv', 1),
    ('open Brownfield.CS (bv32 enc retC)\n', 'open Brownfield.CS (bv32 enc retC)\nopen Brownfield.CP (labsLt)\n', 1),
    (NF_DOC_OLD, NF_DOC_NEW, 1),
    (X_DOC_OLD, X_DOC_NEW, 1),
    ('    (hz64 : z < 2 ^ 64) (hroom : z + 2 ≤ (Lq : Int))\n', '    (hlab : %s) (hroom : z + 2 ≤ (Lq : Int))\n' % LAB, 2),
    ('hz0 hzL hzero hnz hz64 hroom', 'hz0 hzL hzero hnz hlab hroom', 3),
    ('FV.cares_fixed_cv_value ', 'EV.cares_p1_cv_value ', 1),
    ("s1_nostick (FV.eFv' q0 name) (fv_frag_eFv' name q0)", "s1_nostick (EV.eEv' q0 name) (wv_frag_eEv' name q0)", 1),
    ('w:eTyE', 'eTyW', 14), ('w:Γe', 'Γw', 12), ('w:fvTr', 'wvTr', 2),
    ('w:fv_noFaultPV', 'wv_noFaultPV', 2), ('w:cares_fixed_x86_value', 'cares_p1_x86_value', 1),
    ('w:fv_lowerT_link', 'wv_lowerT_link', 1), ('w:fv_frag_typed', 'wv_frag_typed', 2),
    ('w:fv_typedB', 'wv_typedB', 1), ('w:fv_wfB', 'wv_wfB', 1), ('w:fv_fnOk', 'wv_fnOk', 1), ('w:fv_ok2', 'wv_ok2', 1),
    ('w:fv_hlen', 'wv_hlen', 1), ('w:fv_good', 'wv_good', 1), ('w:fv_hT', 'wv_hT', 1),
    ('w:fv_srcInRange_typed', 'wv_srcInRange_typed', 1), ('w:fv_value_typed', 'wv_value_typed', 1),
    ('#print axioms Brownfield.S2BX.fv_noFaultPV', '#print axioms Brownfield.S2BX.wv_noFaultPV', 1),
    ('#print axioms Brownfield.S2BX.cares_fixed_x86_value', '#print axioms Brownfield.S2BX.cares_p1_x86_value', 1),
    ('#stmt_id S3.B.G.compile_x86_noovf Brownfield.S2BX.cares_fixed_x86_value',
     '#stmt_id S3.B.G.compile_x86_noovf Brownfield.S2BX.cares_p1_x86_value', 1),
]
RESIDUE = [r'FV\.', 'eFv', 'eTyE', 'fvTr', 'Γe', r'\bfv_', 'cares_fixed', 'hz64', r'z < 2 \^ 64', 'X86Kv']
RED_LINE = ("  rw [(wv_value_typed q0 name z Lq Ln fq fn hz0 hzL hzero hnz hlab hroom σ σf hP hd hw a w σ' hs hwv).1] at h")


def word(name):
    return r"(?<![A-Za-z0-9_'.])%s(?![A-Za-z0-9_'!?])" % re.escape(name)


def build(derive):
    bad = []
    s = open(os.path.join(S2B, 'X86Fv.lean'), encoding='utf-8').read()
    m = re.match(r'/-\n.*?\n-/\n', s, re.S)
    if not m:
        return None, ['X86Fv: no header block']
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
        bad.append('X86Ev: residue %s' % left)
    return s, bad


def main(argv):
    derive = '--derive' in argv
    out, bad = build(derive)
    if derive:
        print('residue/header problems: %s' % (bad or 'none'))
        return 0
    if bad:
        print('mk_cares_encode_x86: REFUSED, ' + '; '.join(bad), file=sys.stderr)
        return 2
    lines = out.split('\n')
    hits = [i for i, l in enumerate(lines) if l == RED_LINE]
    if len(hits) != 1:
        print('mk_cares_encode_x86: REFUSED, the value rewrite occurs on %d lines' % len(hits), file=sys.stderr)
        return 2
    red = list(lines)
    del red[hits[0]]
    e = [i for i, l in enumerate(red) if l == '  exact ⟨mm, h⟩']
    if len(e) != 1:
        print('mk_cares_encode_x86: REFUSED, the final exact occurs on %d lines' % len(e), file=sys.stderr)
        return 2
    d = argv[argv.index('--dry-run') + 1] if '--dry-run' in argv else None
    targets = [(os.path.join(d, 'X86Ev.lean') if d else os.path.join(S2B, 'X86Ev.lean'), out),
               (os.path.join(d, 'X86EvMutV.lean') if d else os.path.join(ROOT, 'attempts', 'X86EvMutV.lean'), '\n'.join(red))]
    for p, t in targets:
        with open(p, 'x', encoding='utf-8') as f:
            f.write(t)
        print('wrote %s (%d lines, %d B)' % (p, t.count('\n'), len(t.encode('utf-8'))))
    print('the red: deleted line :%d; the final exact is then at :%d, its h at :%d:%d' % (
        hits[0] + 1, e[0] + 1, e[0] + 1, red[e[0]].index('h⟩')))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
