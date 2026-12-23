#!/usr/bin/env python3
"""mk_cares_encode_fixed_typed.py — STATUS-vir row 722 cares_encode_fixed stage 1 (PREDICTIONS-CARES-ENCODE-FIXED-TYPED): write
Brownfield/S2B/TypedFv.lean.

usage: python3 -I tools/mk_cares_encode_fixed_typed.py [--dry-run OUT | --derive]     (any cwd; paths from this file's location)

TypedKv.lean (this row's cares_count instance of TypedS's checker: ONE cap, NO parameters, store-free) under counted
replacements, never retyped (tools/mk_cares_count_typed.py's machinery). Each replacement is (old, new, count): it must occur EXACTLY
`count` times when it is applied (in order), or the tool refuses (rc 2) and writes nothing; --derive prints every measured count and
writes nothing. A whole-word rename is marked `w:`. The output is opened 'x'; --dry-run OUT writes to OUT instead. The writer
differs from cares_count in its term (33 blocks, 23 loads, 6 STORES), its TWO caps (Γ₀ = [CAP_name, CAP_q0], so the mask is
[true, true] and wfB's level 2), and its store clause, which is now LOAD-BEARING (crc32's store-free checker must refuse it). The
capital suffix is E, not F: TypedSf already declares Γf, eTyF, lift_tyF, ctlF_* and ownF_*.
"""
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SRC = os.path.join(ROOT, 'Brownfield', 'S2B', 'TypedKv.lean')
DST = os.path.join(ROOT, 'Brownfield', 'S2B', 'TypedFv.lean')

HDR_OLD = """  STATUS-vir row 722 cares_count stage 1 (PREDICTIONS-CARES-COUNT-TYPED KT1, KT3–KT6): a TypingB derivation for c-ares
  1.11.0's cares_count cap-var term (the VULNERABLE count), by TypedS's checker, reused unchanged. `raiseT` annotates every binder
  `tunit`, so the lifted term is re-annotated by TypedCv's `retypeT` first; the checker then types it by kernel evaluation.
  TypedZv's instance (tools/mk_cares_count_typed.py), re-aimed: ONE cap, NO parameters, a `bits 32` result, and no store."""
HDR_NEW = """  STATUS-vir row 722 cares_encode_fixed stage 1 (PREDICTIONS-CARES-ENCODE-FIXED-TYPED FT1, FT3–FT6): a TypingB derivation for
  c-ares 1.12.0's writer's cap-var term, by TypedS's store-capable checker, reused unchanged. `raiseT` annotates every binder
  `tunit`, so the lifted term is re-annotated by TypedCv's `retypeT` first; the checker then types it by kernel evaluation.
  TypedKv's instance (tools/mk_cares_encode_fixed_typed.py), re-aimed: TWO caps, NO parameters, a `bits 32` result, six stores."""
NS_OLD = """/-- KT4 (c): crc32's checker, which refuses every store, ACCEPTS this term: cares_count has no store, so the store
  clause is NOT load-bearing here (the two checkers differ in that clause only). -/
theorem ctlK_nostore : S2BT.checkT Γk [true] eTyK kvTr = true := by rfl"""
NS_NEW = """/-- FT4 (c): crc32's checker, which refuses every store, REFUSES this term (its six stores), so the store clause is
  load-bearing here (the two checkers differ in that clause only). -/
theorem ctlE_nostore : S2BT.checkT Γe [true, true] eTyE fvTr = false := by rfl"""

# counts DERIVED by --derive over TypedKv.lean (each applied in order), never typed from belief
REPS = [
    (HDR_OLD, HDR_NEW, 1),
    ('import Brownfield.CaresCountCvProbe', 'import Brownfield.CaresEncodeFixedCvProbe', 1),
    ("/-- Γ₀ (T's `--cap-var` header): `[CAP_name]`, one cap. -/", "/-- Γ₀ (T's `--cap-var` header): `[CAP_name, CAP_q0]`, both caps. -/",
     1),
    ('def Γk : Ctx S₂ := [tcap]', 'def Γe : Ctx S₂ := [tcap, tcap]', 1),
    (NS_OLD, NS_NEW, 1),
    ('w:Γk', 'Γe', 6),
    ('w:kvArg', 'fvArg', 2),
    ('KV.eKv', 'FV.eFv', 3),
    ("Its result type is `bits 32`: block 10 (the default) returns\n  len. -/",
     "Its result type is `bits 32`: block 32 (the default) returns\n  retval. -/", 1),
    ('w:kvTa', 'fvTa', 2),
    ('w:kvTr', 'fvTr', 5),
    ('w:eTyK', 'eTyE', 7),
    ('tl_cares_count_mcv', 'tl_cares_encode_fixed_mcv', 1),
    ('/-- KT3: the derivation (its seven loads and the `bits 32` return included). -/',
     '/-- FT3: the derivation (its 23 loads, six stores and the `bits 32` return included). -/', 1),
    ('[true]', '[true, true]', 3),
    ('[false]', '[false, false]', 1),
    ('Tm.wfB 1 eTyE', 'Tm.wfB 2 eTyE', 1),
    ('/-- KT', '/-- FT', 5),
    ('w:lift_tyK', 'lift_tyE', 1), ('w:kv_typedB', 'fv_typedB', 1), ('w:ctlK_untyped', 'ctlE_untyped', 1),
    ('w:ctlK_pair', 'ctlE_pair', 1), ('w:ownK_untracked', 'ownE_untracked', 1),
    ('w:kv_wfB', 'fv_wfB', 1), ('w:kv_fnOk', 'fv_fnOk', 1),
] + [('#print axioms Brownfield.S2BS.' + a, '#print axioms Brownfield.S2BS.' + b, 1) for a, b in (
    # the print lines hold QUALIFIED names, which a word rename never matches (no `.` may precede it)
    ('lift_tyK', 'lift_tyE'), ('kv_typedB', 'fv_typedB'), ('ctlK_untyped', 'ctlE_untyped'), ('ctlK_pair', 'ctlE_pair'),
    ('ctlK_nostore', 'ctlE_nostore'), ('ownK_untracked', 'ownE_untracked'), ('kv_wfB', 'fv_wfB'), ('kv_fnOk', 'fv_fnOk'))]
# nothing of cares_count's may survive (regexes)
RESIDUE = [r'KV\.', 'eKv', 'eTyK', 'kvArg', 'kvTa', 'kvTr', 'Γk', r'\bKT\d', 'ctlK', 'ownK', r'\bkv_', 'cares_count',
           'seven loads', 'one cap', r'\[true\]', r'\[false\]', 'wfB 1 ', 'ACCEPTS', 'no store']


def build(derive):
    s = open(SRC, encoding='utf-8').read()
    bad = []
    for old, new, cnt in REPS:
        if old.startswith('w:'):
            pat = r"(?<![A-Za-z0-9_'.])%s(?![A-Za-z0-9_'!?])" % re.escape(old[2:])
            n = len(re.findall(pat, s))
            s = re.sub(pat, new, s)
        else:
            n = s.count(old)
            s = s.replace(old, new)
        if derive:
            print('%-44r measured %d typed %d%s' % (old[:44], n, cnt, '' if n == cnt else '   <-- MISMATCH'))
        elif n != cnt:
            bad.append('%r occurs %d times, not %d' % (old[:50], n, cnt))
    left = [r for r in RESIDUE if re.search(r, s)]
    if left:
        bad.append('residue %s' % left)
    return s, bad


def main(argv):
    derive = '--derive' in argv
    out, bad = build(derive)
    if derive:
        print('residue problems: %s' % (bad or 'none'))
        return 0
    if bad:
        print('mk_cares_encode_fixed_typed: REFUSED, ' + '; '.join(bad), file=sys.stderr)
        return 2
    dst = argv[argv.index('--dry-run') + 1] if '--dry-run' in argv else DST
    with open(dst, 'x', encoding='utf-8') as f:
        f.write(out)
    print('wrote %s (%d lines, %d B)' % (dst if dst != DST else os.path.relpath(DST, ROOT), out.count('\n'),
                                          len(out.encode('utf-8'))))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
