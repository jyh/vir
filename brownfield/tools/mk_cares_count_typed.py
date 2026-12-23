#!/usr/bin/env python3
"""mk_cares_count_typed.py — STATUS-vir row 722 cares_count stage 1 (PREDICTIONS-CARES-COUNT-TYPED): write Brownfield/S2B/TypedKv.lean.

usage: python3 -I tools/mk_cares_count_typed.py [--dry-run OUT]     (any cwd; paths are taken from this file's location)

TypedZv.lean (this row's cares_size_fixed instance of TypedS's checker: ONE cap, NO parameters, store-free) under counted
replacements, never retyped (tools/mk_cares_size_typed.py's machinery). Each replacement is (old, new, count): it must occur EXACTLY
`count` times when it is applied (in order), or the tool refuses (rc 2) and writes nothing. A whole-word rename is marked `w:`.
The output is opened 'x'; --dry-run OUT writes to OUT instead. cares_count differs from cares_size_fixed only in its term (11
blocks, 7 loads) and its result: block 10 returns len, a `bits 32`.
"""
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SRC = os.path.join(ROOT, 'Brownfield', 'S2B', 'TypedZv.lean')
DST = os.path.join(ROOT, 'Brownfield', 'S2B', 'TypedKv.lean')

HDR_OLD = """  STATUS-vir row 722 stage 1 (PREDICTIONS-CARES-SIZE-TYPED ZT1, ZT3–ZT6): a TypingB derivation for c-ares 1.12.0's
  cares_size_fixed cap-var term, by TypedS's checker, reused unchanged. `raiseT` annotates every binder `tunit`, so the lifted term
  is re-annotated by TypedCv's `retypeT` first; the checker then types it by kernel evaluation. TypedAv's instance
  (tools/mk_cares_size_typed.py), re-aimed: ONE cap, NO parameters (nothing is bound before the fix), a `bits 64` result, and no
  store."""
HDR_NEW = """  STATUS-vir row 722 cares_count stage 1 (PREDICTIONS-CARES-COUNT-TYPED KT1, KT3–KT6): a TypingB derivation for c-ares
  1.11.0's cares_count cap-var term (the VULNERABLE count), by TypedS's checker, reused unchanged. `raiseT` annotates every binder
  `tunit`, so the lifted term is re-annotated by TypedCv's `retypeT` first; the checker then types it by kernel evaluation.
  TypedZv's instance (tools/mk_cares_count_typed.py), re-aimed: ONE cap, NO parameters, a `bits 32` result, and no store."""

# counts DERIVED by a dry pass over TypedZv.lean (each applied in order), never typed from belief
REPS = [
    (HDR_OLD, HDR_NEW, 1),
    ('import Brownfield.CaresSizeCvProbe', 'import Brownfield.CaresCountCvProbe', 1),
    ('w:Γz', 'Γk', 8),
    ('w:zvArg', 'kvArg', 2),
    ('ZV.eZv', 'KV.eKv', 3),
    ("Its result type is `bits 64`: block 3 (the default) returns\n  `n + 2`. -/",
     "Its result type is `bits 32`: block 10 (the default) returns\n  len. -/", 1),
    ('w:zvTa', 'kvTa', 2),
    ('def zvTr : Ty₂ := .base (.bits .w64)', 'def kvTr : Ty₂ := .base (.bits .w32)', 1),
    ('w:zvTr', 'kvTr', 5),
    ('w:eTyZ', 'eTyK', 8),
    ('tl_cares_size_fixed_mcv', 'tl_cares_count_mcv', 1),
    ('/-- ZT3: the derivation (its one load and the `bits 64` return included). -/',
     '/-- KT3: the derivation (its seven loads and the `bits 32` return included). -/', 1),
    ('cares_size_fixed has no store, so the store\n  clause', 'cares_count has no store, so the store\n  clause', 1),
    ('/-- ZT', '/-- KT', 6),
    ('w:lift_tyZ', 'lift_tyK', 1), ('w:zv_typedB', 'kv_typedB', 1), ('w:ctlZ_untyped', 'ctlK_untyped', 1),
    ('w:ctlZ_pair', 'ctlK_pair', 1), ('w:ctlZ_nostore', 'ctlK_nostore', 1), ('w:ownZ_untracked', 'ownK_untracked', 1),
    ('w:zv_wfB', 'kv_wfB', 1), ('w:zv_fnOk', 'kv_fnOk', 1),
] + [('#print axioms Brownfield.S2BS.' + a, '#print axioms Brownfield.S2BS.' + b, 1) for a, b in (
    # the print lines hold QUALIFIED names, which a word rename never matches (no `.` may precede it)
    ('lift_tyZ', 'lift_tyK'), ('zv_typedB', 'kv_typedB'), ('ctlZ_untyped', 'ctlK_untyped'), ('ctlZ_pair', 'ctlK_pair'),
    ('ctlZ_nostore', 'ctlK_nostore'), ('ownZ_untracked', 'ownK_untracked'), ('zv_wfB', 'kv_wfB'), ('zv_fnOk', 'kv_fnOk'))]
# nothing of cares_size_fixed's may survive (regexes); 'D6' itself only in control (b)'s docstring, once
RESIDUE = [r'ZV\.', 'eZv', 'eTyZ', 'zvArg', 'zvTa', 'zvTr', 'Γz', r'\bZT\d', 'ctlZ', 'ownZ', r'\bzv_', 'cares_size', 'bits 64',
           r'\.w64', r'n \+ 2', 'one load']


def main(argv):
    s = open(SRC, encoding='utf-8').read()
    counts = []
    for old, new, cnt in REPS:
        if old.startswith('w:'):
            pat = r"(?<![A-Za-z0-9_'.])%s(?![A-Za-z0-9_'!?])" % re.escape(old[2:])
            n = len(re.findall(pat, s))
            counts.append(n)
            if n != cnt:
                print('mk_cares_count_typed: REFUSED, %r occurs %d times, not %d' % (old, n, cnt), file=sys.stderr)
                return 2
            s = re.sub(pat, new, s)
        else:
            n = s.count(old)
            counts.append(n)
            if n != cnt:
                print('mk_cares_count_typed: REFUSED, %r occurs %d times, not %d' % (old[:60], n, cnt), file=sys.stderr)
                return 2
            s = s.replace(old, new)
    left = [r for r in RESIDUE if re.search(r, s)]
    if s.count('D6') != 1 or "D6's `prod tbool tint`" not in s:
        left.append('D6 (%d)' % s.count('D6'))
    if left:
        print('mk_cares_count_typed: REFUSED, residue %s' % left, file=sys.stderr)
        return 2
    out = argv[argv.index('--dry-run') + 1] if '--dry-run' in argv else DST
    with open(out, 'x', encoding='utf-8') as f:
        f.write(s)
    print('wrote %s (%d lines, %d B; %d replacements applied, %d occurrences)' % (
        os.path.relpath(out, ROOT) if out == DST else out, s.count('\n'), len(s.encode('utf-8')), len(REPS), sum(counts)))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
