#!/usr/bin/env python3
"""mk_cares_encode_typed.py — STATUS-vir row 722 cares_encode stage 1 (PREDICTIONS-CARES-ENCODE-TYPED): write
Brownfield/S2B/TypedEv.lean.

usage: python3 -I tools/mk_cares_encode_typed.py [--dry-run OUT | --derive]     (any cwd; paths from this file's location)

TypedFv.lean (this row's 1.12.0 writer instance of TypedS's checker: TWO caps, NO parameters, six stores) under counted
replacements, never retyped (tools/mk_cares_encode_fixed_typed.py's machinery). Each replacement is (old, new, count): it must
occur EXACTLY `count` times when applied (in order), or the tool refuses (rc 2) and writes nothing; --derive prints every measured
count and writes nothing. A whole-word rename is marked `w:`. The output is opened 'x'; --dry-run OUT writes to OUT instead. The
1.11.0 writer's term differs from the 1.12.0 one in len's WIDTH only (RESULTS-CARES-ENCODE-CV0 EC5: 15 token spans), so the
instance is TypedFv's with the names changed. Suffix W (the vulnerable Writer): TypedSv and others hold the V names.
"""
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SRC = os.path.join(ROOT, 'Brownfield', 'S2B', 'TypedFv.lean')
DST = os.path.join(ROOT, 'Brownfield', 'S2B', 'TypedEv.lean')
HDR_OLD = """  STATUS-vir row 722 cares_encode_fixed stage 1 (PREDICTIONS-CARES-ENCODE-FIXED-TYPED FT1, FT3–FT6): a TypingB derivation for
  c-ares 1.12.0's writer's cap-var term, by TypedS's store-capable checker, reused unchanged. `raiseT` annotates every binder
  `tunit`, so the lifted term is re-annotated by TypedCv's `retypeT` first; the checker then types it by kernel evaluation.
  TypedKv's instance (tools/mk_cares_encode_fixed_typed.py), re-aimed: TWO caps, NO parameters, a `bits 32` result, six stores."""
HDR_NEW = """  STATUS-vir row 722 cares_encode stage 1 (PREDICTIONS-CARES-ENCODE-TYPED WT1, WT3–WT6): a TypingB derivation for c-ares
  1.11.0's VULNERABLE writer's cap-var term, by TypedS's store-capable checker, reused unchanged. `raiseT` annotates every binder
  `tunit`, so the lifted term is re-annotated by TypedCv's `retypeT` first; the checker then types it by kernel evaluation.
  TypedFv's instance (tools/mk_cares_encode_typed.py), re-aimed: the same shape, len a `bits 32` word (1.12.0: `bits 64`)."""
# counts DERIVED by --derive over TypedFv.lean (each applied in order), never typed from belief
REPS = [
    (HDR_OLD, HDR_NEW, 1),
    ('import Brownfield.CaresEncodeFixedCvProbe', 'import Brownfield.CaresEncodeCvProbe', 1),
    ('w:Γe', 'Γw', 8),
    ('FV.eFv', 'EV.eEv', 3),
    ('w:fvArg', 'wvArg', 2), ('w:fvTa', 'wvTa', 2), ('w:fvTr', 'wvTr', 6), ('w:eTyE', 'eTyW', 8),
    ('tl_cares_encode_fixed_mcv', 'tl_cares_encode_mcv', 1),
    ('/-- FT', '/-- WT', 7),
    ('w:lift_tyE', 'lift_tyW', 1), ('w:fv_typedB', 'wv_typedB', 1), ('w:ctlE_untyped', 'ctlW_untyped', 1),
    ('w:ctlE_pair', 'ctlW_pair', 1), ('w:ctlE_nostore', 'ctlW_nostore', 1), ('w:ownE_untracked', 'ownW_untracked', 1),
    ('w:fv_wfB', 'wv_wfB', 1), ('w:fv_fnOk', 'wv_fnOk', 1),
] + [('#print axioms Brownfield.S2BS.' + a, '#print axioms Brownfield.S2BS.' + b, 1) for a, b in (
    ('lift_tyE', 'lift_tyW'), ('fv_typedB', 'wv_typedB'), ('ctlE_untyped', 'ctlW_untyped'), ('ctlE_pair', 'ctlW_pair'),
    ('ctlE_nostore', 'ctlW_nostore'), ('ownE_untracked', 'ownW_untracked'), ('fv_wfB', 'wv_wfB'), ('fv_fnOk', 'wv_fnOk'))]
RESIDUE = [r'FV\.', 'eFv', 'eTyE', 'fvArg', 'fvTa', 'fvTr', 'Γe', r'\bFT\d', 'ctlE', 'ownE', r'\bfv_', 'cares_encode_fixed',
           'lift_tyE']


def build(derive):
    s = open(SRC, encoding='utf-8').read()
    bad = []
    for old, new, cnt in REPS:
        if old.startswith('w:'):
            pat = r"(?<![A-Za-z0-9_'.])%s(?![A-Za-z0-9_'!?])" % re.escape(old[2:])
            n = len(re.findall(pat, s))
            s = re.sub(pat, lambda _m, new=new: new, s)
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
        print('mk_cares_encode_typed: REFUSED, ' + '; '.join(bad), file=sys.stderr)
        return 2
    dst = argv[argv.index('--dry-run') + 1] if '--dry-run' in argv else DST
    with open(dst, 'x', encoding='utf-8') as f:
        f.write(out)
    print('wrote %s (%d lines, %d B)' % (dst, out.count('\n'), len(out.encode('utf-8'))))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
