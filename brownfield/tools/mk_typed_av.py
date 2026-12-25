#!/usr/bin/env python3
"""mk_typed_av.py — STATUS-vir row 588 stage 1 (PREDICTIONS-ADLER-TYPED): write Brownfield/S2B/TypedAv.lean from TypedUv.lean.

usage: python3 -I tools/mk_typed_av.py [--dry-run OUT]     (any cwd; paths are taken from this file's location)

TypedUv.lean (row 586 stage 1: D6's instance of TypedS's checker) under counted replacements, never retyped. Each replacement is
(old, new, count): it must occur EXACTLY `count` times when it is applied (in order), or the tool refuses (rc 2) and writes
nothing. A whole-word rename is marked `w:`. The output is opened 'x' (it must not exist); --dry-run OUT writes to OUT instead.
"""
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SRC = os.path.join(ROOT, 'Brownfield', 'S2B', 'TypedUv.lean')
DST = os.path.join(ROOT, 'Brownfield', 'S2B', 'TypedAv.lean')

HDR_OLD = """  STATUS-vir row 586 stage 1 (PREDICTIONS-SUDO-D6-TYPED TU1, TU3–TU6): a TypingB derivation for D6's cap-var term (sudo's FIXED
  unescape loop over packed arguments), by TypedS's store-capable checker, reused unchanged. `raiseT` annotates every binder `tunit`,
  so the lifted term is re-annotated by TypedCv's `retypeT` first; the checker then types it by kernel evaluation. TypedSv's
  instance section, re-aimed: two `ofInt .w64` binds (size, k) before the fix, and a POINTER result `prod tbool tint`."""
HDR_NEW = """  STATUS-vir row 588 stage 1 (PREDICTIONS-ADLER-TYPED TA1, TA3–TA6): a TypingB derivation for adler32_z's cap-var term, by
  TypedS's checker, reused unchanged. `raiseT` annotates every binder `tunit`, so the lifted term is re-annotated by TypedCv's
  `retypeT` first; the checker then types it by kernel evaluation. TypedUv's instance section (tools/mk_typed_av.py), re-aimed: ONE
  cap, two `ofInt .w64` binds (adler, len) before the fix, a `bits 64` result, and no store."""

REPS = [
    (HDR_OLD, HDR_NEW, 1),
    ('import Brownfield.UnescD6CvProbe', 'import Brownfield.AdlerCvProbe', 1),
    ("/-- Γ₀ (T's `--cap-var` header): `[CAP_from, CAP_user_args]`, both caps. -/\ndef Γu : Ctx S₂ := [tcap, tcap]",
     "/-- Γ₀ (T's `--cap-var` header): `[CAP_buf]`, one cap. -/\ndef Γa : Ctx S₂ := [tcap]", 1),
    ('w:Γu', 'Γa', 7),
    ('(size, then k)', '(adler, then len)', 1),
    ('w:uvArg', 'avArg', 2),
    ('UV.eUv 0 0', 'AV.eAv 0 0', 2),
    ("Its result type is a POINTER: block 18 returns `pair (bool false) (int 0)`\n  (NULL) or `pair (bool true) o`, an offset into "
     "user_args. -/", "Its result type is `bits 64`: block 30 returns the retval\n  slot. -/", 1),
    ('w:uvTa', 'avTa', 2),
    ('def uvTr : Ty₂ := .prod tbool tint', 'def avTr : Ty₂ := .base (.bits .w64)', 1),
    ('w:uvTr', 'avTr', 5),
    ('def eTyU (size k : Int) : Tm₂ := retypeT (avTa, avTr) Γa (UV.eUv size k)',
     'def eTyA (adler len : Int) : Tm₂ := retypeT (avTa, avTr) Γa (AV.eAv adler len)', 1),
    ('/-- TU1:', '/-- TA1:', 1),
    ('theorem lift_tyU (size k : Int) : lowerT (eTyU size k) = tl_unesc_packed_fixed_mcv size k := rfl',
     'theorem lift_tyA (adler len : Int) : lowerT (eTyA adler len) = tl_adler_cv adler len := rfl', 1),
    ('/-- TU3: the derivation, for every size and k (the 8 stores and the pointer return included). -/',
     '/-- TA3: the derivation, for every adler and len (the 35 loads and the `bits 64` return included). -/', 1),
    ('theorem uv_typedB (size k : Int) : HasTypeB Γa [true, true] (eTyU size k) avTr',
     'theorem av_typedB (adler len : Int) : HasTypeB Γa [true] (eTyA adler len) avTr', 1),
    ('/-- TU4 (a):', '/-- TA4 (a):', 1),
    ('w:ctlU_untyped', 'ctlA_untyped', 1),
    ("/-- TU4 (b): the result type is constrained: strlcpy's `bits 64` is refused. -/",
     "/-- TA4 (b): the result type is constrained: D6's `prod tbool tint` is refused. -/", 1),
    ('theorem ctlU_bits : checkT Γa [true, true] (eTyU 0 0) (.base (.bits .w64)) = false',
     'theorem ctlA_pair : checkT Γa [true] (eTyA 0 0) (.prod tbool tint) = false', 1),
    ('/-- TU4 (c): crc32\'s checker, which refuses every store, refuses this term, so the store clause is load-bearing. -/',
     '/-- TA4 (c): crc32\'s checker, which refuses every store, ACCEPTS this term: adler has no store, so the store clause is NOT\n'
     '  load-bearing here (the two checkers differ in that clause only). -/', 1),
    ('theorem ctlU_nostore : S2BT.checkT Γa [true, true] (eTyU 0 0) avTr = false',
     'theorem ctlA_nostore : S2BT.checkT Γa [true] (eTyA 0 0) avTr = true', 1),
    ('/-- TU5:', '/-- TA5:', 1),
    ('theorem ownU_untracked : checkT Γa [false, false] (eTyU 0 0) avTr = true',
     'theorem ownA_untracked : checkT Γa [false] (eTyA 0 0) avTr = true', 1),
    ('/-- TU6:', '/-- TA6:', 1),
    ('theorem uv_wfB (size k : Int) : Tm.wfB 2 (eTyU size k) = true', 'theorem av_wfB (adler len : Int) : Tm.wfB 1 (eTyA adler len) = true', 1),
    ('theorem uv_fnOk (size k : Int) : Tm.fnOk (eTyU size k) = true', 'theorem av_fnOk (adler len : Int) : Tm.fnOk (eTyA adler len) = true', 1),
    ('ctlA_untyped : checkT Γa [true, true] (AV.eAv 0 0)', 'ctlA_untyped : checkT Γa [true] (AV.eAv 0 0)', 1),
] + [('#print axioms Brownfield.S2BS.' + a, '#print axioms Brownfield.S2BS.' + b, 1) for a, b in (
    # the print lines hold QUALIFIED names, which a word rename never matches (no `.` may precede it)
    ('lift_tyU', 'lift_tyA'), ('uv_typedB', 'av_typedB'), ('ctlU_untyped', 'ctlA_untyped'), ('ctlU_bits', 'ctlA_pair'),
    ('ctlU_nostore', 'ctlA_nostore'), ('ownU_untracked', 'ownA_untracked'), ('uv_wfB', 'av_wfB'), ('uv_fnOk', 'av_fnOk'))]
# nothing of D6's may survive in the output's code or prose (regexes); 'D6' itself only in control (b)'s docstring, once
RESIDUE = [r'UV\.', 'eUv', 'eTyU', 'uvArg', 'uvTa', 'uvTr', 'Γu', r'\bsize\b', r'\bTU\d', r'\bU_', 'ctlU', 'ownU', r'\buv_',
           'tl_unesc', 'POINTER', 'store clause is load-bearing']


def main(argv):
    s = open(SRC, encoding='utf-8').read()
    for old, new, cnt in REPS:
        if old.startswith('w:'):
            pat = r"(?<![A-Za-z0-9_'.])%s(?![A-Za-z0-9_'!?])" % re.escape(old[2:])
            n = len(re.findall(pat, s))
            if n != cnt:
                print('mk_typed_av: REFUSED, %r occurs %d times, not %d' % (old, n, cnt), file=sys.stderr)
                return 2
            s = re.sub(pat, new, s)
        else:
            n = s.count(old)
            if n != cnt:
                print('mk_typed_av: REFUSED, %r occurs %d times, not %d' % (old[:60], n, cnt), file=sys.stderr)
                return 2
            s = s.replace(old, new)
    left = [r for r in RESIDUE if re.search(r, s)]
    if s.count('D6') != 1 or "D6's `prod tbool tint`" not in s:
        left.append('D6 (%d)' % s.count('D6'))
    if left:
        print('mk_typed_av: REFUSED, residue %s' % left, file=sys.stderr)
        return 2
    out = argv[argv.index('--dry-run') + 1] if '--dry-run' in argv else DST
    with open(out, 'x', encoding='utf-8') as f:
        f.write(s)
    print('wrote %s (%d lines, %d B; %d replacements applied)' % (os.path.relpath(out, ROOT) if out == DST else out,
                                                                  s.count('\n'), len(s.encode('utf-8')), len(REPS)))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
