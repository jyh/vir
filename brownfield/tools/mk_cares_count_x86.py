#!/usr/bin/env python3
"""mk_cares_count_x86.py — STATUS-vir row 722 cares_count stage 4 (PREDICTIONS-CARES-COUNT-X86): Brownfield/S2B/X86Kv.lean and
the red attempts/X86KvMutV.lean, from this row's cares_size_fixed file (X86Zv), never retyped.

usage: python3 -I tools/mk_cares_count_x86.py [--dry-run DIR | --derive]     (any cwd; paths from this file's location)

The header comment (the first `/- … -/` block) is replaced whole; then ordered (old, new, count) replacements, `w:` marking a
whole-word rename; each must occur EXACTLY `count` times when applied, or the tool refuses (rc 2) and writes nothing. --derive
prints every measured count (ignoring the expected ones) and writes nothing. A residue check refuses any name of
cares_size_fixed's left in the output. Outputs are opened 'x' (they must not exist); --dry-run DIR writes into DIR instead.
The two terms have the same shape for this file (NO parameters, ONE cap). What differs is the value: cares_count's claim takes
`hK : cntK name fn z < 2 ^ 31` where cares_size_fixed's took `hz63`, and returns `cntK` as `bits 32`. The source-range premise
is stage 3's `kv_srcInRange_typed`, at the SAME bound (Ln ≤ 2⁶⁰, from Placed) as the size function's.
The red is X86Kv with ONE line deleted (the value rewrite by kv_value_typed), as tools/mk_cares_size_x86_red.py.
"""
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
S2B = os.path.join(ROOT, 'Brownfield', 'S2B')

HDR = """/-
  STATUS-vir row 722 cares_count stage 4 (PREDICTIONS-CARES-COUNT-X86 KX1–KX3): c-ares 1.11.0's cares_count VALUE (the
  VULNERABLE count) through the x86 edge, by G (`S3.B.G.compile_x86_noovf`) at its instance. This row's X86Zv (the size
  function), re-aimed by tools/mk_cares_count_x86.py; X86Zv is not edited:
  - `kv_noFaultPV`: S3's NoFaultP for the typed instance from the cap-var VALUE triple's safety half over eKv' (X86Zv's text, the
    triple changed): cares_count has no separate safety triple, so the value triple carries the no-fault half;
  - `cares_count_x86_value`: ONE application of G and ONE rewrite by stage 2's value (`kv_value_typed`), with ONE cap
    (`envRel_cap1`) and NO range hypotheses (the term has no parameters): the compiled code does not fault and returns cntK.
-/
"""
NF_DOC_OLD = """/-- S3's NoFaultP for cares_size_fixed's typed instance, from the cap-var VALUE triple's safety half over eZv' (p1's
    up_noFaultPV text, the triple changed). -/"""
NF_DOC_NEW = """/-- S3's NoFaultP for cares_count's typed instance, from the cap-var VALUE triple's safety half over eKv' (the size
    function's text, the triple changed). -/"""
X_DOC_OLD = """/-- **cares_size_x86_value.** Every terminating source run of cares_size_fixed's typed instance is matched, at some x86 step
    count, by an x86 state R3-related to a word run that ends `done` with words VRel-related to strlen(name) + 2 (`bits 64`), or by
    a resource exit, when name's first zero byte is at z inside its region (z < 2^63). From G at the instance and ONE rewrite by
    zv_value_typed. -/"""
X_DOC_NEW = """/-- **cares_count_x86_value.** Every terminating source run of cares_count's typed instance is matched, at some x86 step
    count, by an x86 state R3-related to a word run that ends `done` with words VRel-related to cntK (the VULNERABLE count,
    `bits 32`), or by a resource exit, when name's first zero byte is at z inside its region and cntK < 2^31. From G at the
    instance and ONE rewrite by kv_value_typed. -/"""

# [(old, new, count)] — counts DERIVED by --derive, never typed from belief
REPS = [
    ('import Brownfield.S2B.EnvZv', 'import Brownfield.S2B.EnvKv', 1),
    ('import Brownfield.S2B.SrcTypedZv', 'import Brownfield.S2B.SrcTypedKv', 1),
    ('import Brownfield.S2B.TransferZv', 'import Brownfield.S2B.TransferKv', 1),
    ('open Brownfield.SL (NoZ)\n', 'open Brownfield.SL (NoZ)\nopen Brownfield.CK (cntK)\n', 1),
    (NF_DOC_OLD, NF_DOC_NEW, 1),
    (X_DOC_OLD, X_DOC_NEW, 1),
    ('    (hz63 : z < 2 ^ 63)\n', '    (hK : cntK name fn z < 2 ^ 31)\n', 2),
    ('ZV.cares_size_cv_value name z Ln fn hz0 hzL hzero hnz hz63', 'KV.cares_count_cv_value name z Ln fn hz0 hzL hzero hnz hK', 1),
    ('zv_noFaultPV name z Ln fn hz0 hzL hzero hnz hz63', 'kv_noFaultPV name z Ln fn hz0 hzL hzero hnz hK', 1),
    ('zv_value_typed name z Ln fn hz0 hzL hzero hnz hz63', 'kv_value_typed name z Ln fn hz0 hzL hzero hnz hK', 1),
    ('valOf (.const (.bits .w64 (BitVec.ofInt 64 (z + 2))) : Atom₂)',
     'valOf (.const (.bits .w32 (BitVec.ofNat 32 (cntK name fn z))) : Atom₂)', 1),
    ("ZV.eZv'", "KV.eKv'", 1),
    ('w:eTyZ', 'eTyK', 14), ('w:Γz', 'Γk', 12), ('w:zvTr', 'kvTr', 2),
    ('w:zv_noFaultPV', 'kv_noFaultPV', 1), ('w:cares_size_x86_value', 'cares_count_x86_value', 1),
    ("w:zv_frag_eZv'", "kv_frag_eKv'", 1), ('w:zv_lowerT_link', 'kv_lowerT_link', 1), ('w:zv_frag_typed', 'kv_frag_typed', 2),
    ('w:zv_typedB', 'kv_typedB', 1), ('w:zv_wfB', 'kv_wfB', 1), ('w:zv_fnOk', 'kv_fnOk', 1), ('w:zv_ok2', 'kv_ok2', 1),
    ('w:zv_hlen', 'kv_hlen', 1), ('w:zv_good', 'kv_good', 1), ('w:zv_hT', 'kv_hT', 1),
    ('w:zv_srcInRange_typed', 'kv_srcInRange_typed', 1),
    ('#print axioms Brownfield.S2BX.zv_noFaultPV', '#print axioms Brownfield.S2BX.kv_noFaultPV', 1),
    ('#print axioms Brownfield.S2BX.cares_size_x86_value', '#print axioms Brownfield.S2BX.cares_count_x86_value', 1),
    ('#stmt_id S3.B.G.compile_x86_noovf Brownfield.S2BX.cares_size_x86_value',
     '#stmt_id S3.B.G.compile_x86_noovf Brownfield.S2BX.cares_count_x86_value', 1),
]
RESIDUE = [r'ZV\.', 'eZv', 'eTyZ', 'zvTr', 'Γz', r'\bzv_', 'cares_size', 'bits 64', r'\.w64', r'z \+ 2', 'hz63',
           'strlen', 'z < 2\\^63', 'z < 2 \\^ 63']
RED_LINE = "  rw [(kv_value_typed name z Ln fn hz0 hzL hzero hnz hK σ σf hP hd hw a w σ' hs hwv).1] at h"


def word(name):
    return r"(?<![A-Za-z0-9_'.])%s(?![A-Za-z0-9_'!?])" % re.escape(name)


def build(derive):
    bad = []
    s = open(os.path.join(S2B, 'X86Zv.lean'), encoding='utf-8').read()
    m = re.match(r'/-\n.*?\n-/\n', s, re.S)
    if not m:
        return None, ['X86Zv: no header block']
    s = HDR + s[m.end():]
    for old, new, cnt in REPS:
        if old.startswith('w:'):
            n = len(re.findall(word(old[2:]), s))
            s = re.sub(word(old[2:]), new, s)
        else:
            n = s.count(old)
            s = s.replace(old, new)
        if derive:
            print('%-44r measured %d typed %d%s' % (old[:44], n, cnt, '' if n == cnt else '   <-- MISMATCH'))
        elif n != cnt:
            bad.append('%r occurs %d times, not %d' % (old[:50], n, cnt))
    left = [r for r in RESIDUE if re.search(r, s)]
    if left:
        bad.append('X86Kv: residue %s' % left)
    return s, bad


def main(argv):
    derive = '--derive' in argv
    out, bad = build(derive)
    if derive:
        print('residue/header problems: %s' % (bad or 'none'))
        return 0
    if bad:
        print('mk_cares_count_x86: REFUSED, ' + '; '.join(bad), file=sys.stderr)
        return 2
    lines = out.split('\n')
    hits = [i for i, l in enumerate(lines) if l == RED_LINE]
    if len(hits) != 1:
        print('mk_cares_count_x86: REFUSED, the value rewrite occurs on %d lines' % len(hits), file=sys.stderr)
        return 2
    red = list(lines)
    del red[hits[0]]
    e = [i for i, l in enumerate(red) if l == '  exact ⟨mm, h⟩']
    if len(e) != 1:
        print('mk_cares_count_x86: REFUSED, the final exact occurs on %d lines' % len(e), file=sys.stderr)
        return 2
    d = argv[argv.index('--dry-run') + 1] if '--dry-run' in argv else None
    targets = [(os.path.join(d, 'X86Kv.lean') if d else os.path.join(S2B, 'X86Kv.lean'), out),
               (os.path.join(d, 'X86KvMutV.lean') if d else os.path.join(ROOT, 'attempts', 'X86KvMutV.lean'), '\n'.join(red))]
    for p, t in targets:
        with open(p, 'x', encoding='utf-8') as f:
            f.write(t)
        print('wrote %s (%d lines, %d B)' % (os.path.relpath(p, ROOT) if not d else p, t.count('\n'), len(t.encode('utf-8'))))
    print('the red: deleted line :%d; the final exact is then at :%d, its h at :%d:%d' % (
        hits[0] + 1, e[0] + 1, e[0] + 1, red[e[0]].index('h⟩')))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
