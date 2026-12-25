#!/usr/bin/env python3
"""mk_cares_size_typed.py — STATUS-vir row 722 stage 1 (PREDICTIONS-CARES-SIZE-TYPED): write Brownfield/S2B/TypedZv.lean from TypedAv.lean.

usage: python3 -I tools/mk_cares_size_typed.py [--dry-run OUT]     (any cwd; paths are taken from this file's location)

TypedAv.lean (row 588 stage 1: adler32_z's instance of TypedS's checker; ONE cap, store-free, a `bits 64` result) under counted
replacements, never retyped (tools/mk_typed_av.py's machinery). Each replacement is (old, new, count): it must occur EXACTLY `count`
times when it is applied (in order), or the tool refuses (rc 2) and writes nothing. A whole-word rename is marked `w:`. The
output is opened 'x' (it must not exist); --dry-run OUT writes to OUT instead. cares_size_fixed's term has NO parameters, so the
instance drops adler's two `ofInt .w64` binds: the fix's argument is the term's own `.app`, read under no binder, `inferA` runs
in Γ₀ alone, and every `(adler len : Int)` binder and its application go.
"""
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SRC = os.path.join(ROOT, 'Brownfield', 'S2B', 'TypedAv.lean')
DST = os.path.join(ROOT, 'Brownfield', 'S2B', 'TypedZv.lean')

HDR_OLD = """  STATUS-vir row 588 stage 1 (PREDICTIONS-ADLER-TYPED TA1, TA3–TA6): a TypingB derivation for adler32_z's cap-var term, by
  TypedS's checker, reused unchanged. `raiseT` annotates every binder `tunit`, so the lifted term is re-annotated by TypedCv's
  `retypeT` first; the checker then types it by kernel evaluation. TypedUv's instance section (tools/mk_typed_av.py), re-aimed: ONE
  cap, two `ofInt .w64` binds (adler, len) before the fix, a `bits 64` result, and no store."""
HDR_NEW = """  STATUS-vir row 722 stage 1 (PREDICTIONS-CARES-SIZE-TYPED ZT1, ZT3–ZT6): a TypingB derivation for c-ares 1.12.0's
  cares_size_fixed cap-var term, by TypedS's checker, reused unchanged. `raiseT` annotates every binder `tunit`, so the lifted term
  is re-annotated by TypedCv's `retypeT` first; the checker then types it by kernel evaluation. TypedAv's instance
  (tools/mk_cares_size_typed.py), re-aimed: ONE cap, NO parameters (nothing is bound before the fix), a `bits 64` result, and no
  store."""
ARG_OLD = """/-- The term's own argument tuple: the atom the fix is applied to, under its two `ofInt .w64` binds (adler, then len). -/
def avArg : Atom₂ :=
  match AV.eAv 0 0 with
  | .letOp _ _ _ (.letOp _ _ _ (.app _ x)) => x
  | _ => .const .unit"""
ARG_NEW = """/-- The term's own argument tuple: the atom the fix is applied to (the term has NO parameters, so nothing is bound before
  the fix). -/
def zvArg : Atom₂ :=
  match ZV.eZv with
  | .app _ x => x
  | _ => .const .unit"""
NOSTORE_OLD = """/-- TA4 (c): crc32's checker, which refuses every store, ACCEPTS this term: adler has no store, so the store clause is NOT
  load-bearing here (the two checkers differ in that clause only). -/"""
NOSTORE_NEW = """/-- ZT4 (c): crc32's checker, which refuses every store, ACCEPTS this term: cares_size_fixed has no store, so the store
  clause is NOT load-bearing here (the two checkers differ in that clause only). -/"""

# counts DERIVED by a dry pass over TypedAv.lean (each applied in order), never typed from belief
REPS = [
    (HDR_OLD, HDR_NEW, 1),
    ('import Brownfield.AdlerCvProbe', 'import Brownfield.CaresSizeCvProbe', 1),
    ("/-- Γ₀ (T's `--cap-var` header): `[CAP_buf]`, one cap. -/\ndef Γa : Ctx S₂ := [tcap]",
     "/-- Γ₀ (T's `--cap-var` header): `[CAP_name]`, one cap. -/\ndef Γz : Ctx S₂ := [tcap]", 1),
    ('w:Γa', 'Γz', 7),
    (ARG_OLD, ARG_NEW, 1),
    ('w:avArg', 'zvArg', 1),
    ("Its result type is `bits 64`: block 30 returns the retval\n  slot. -/",
     "Its result type is `bits 64`: block 3 (the default) returns\n  `n + 2`. -/", 1),
    ('def avTa : Ty₂ := (inferA (.base (.bits .w64) :: .base (.bits .w64) :: Γz) zvArg).getD tunit',
     'def zvTa : Ty₂ := (inferA Γz zvArg).getD tunit', 1),
    ('w:avTa', 'zvTa', 1),
    ('w:avTr', 'zvTr', 6),
    ('def eTyA (adler len : Int) : Tm₂ := retypeT (zvTa, zvTr) Γz (AV.eAv adler len)',
     'def eTyZ : Tm₂ := retypeT (zvTa, zvTr) Γz ZV.eZv', 1),
    ('/-- TA1:', '/-- ZT1:', 1),
    ('theorem lift_tyA (adler len : Int) : lowerT (eTyA adler len) = tl_adler_cv adler len := rfl',
     'theorem lift_tyZ : lowerT eTyZ = tl_cares_size_fixed_mcv := rfl', 1),
    ('/-- TA3: the derivation, for every adler and len (the 35 loads and the `bits 64` return included). -/',
     '/-- ZT3: the derivation (its one load and the `bits 64` return included). -/', 1),
    ('theorem av_typedB (adler len : Int) : HasTypeB Γz [true] (eTyA adler len) zvTr',
     'theorem zv_typedB : HasTypeB Γz [true] eTyZ zvTr', 1),
    ('/-- TA4 (a):', '/-- ZT4 (a):', 1),
    ('theorem ctlA_untyped : checkT Γz [true] (AV.eAv 0 0) zvTr = false',
     'theorem ctlZ_untyped : checkT Γz [true] ZV.eZv zvTr = false', 1),
    ('/-- TA4 (b):', '/-- ZT4 (b):', 1),
    ('theorem ctlA_pair : checkT Γz [true] (eTyA 0 0) (.prod tbool tint) = false',
     'theorem ctlZ_pair : checkT Γz [true] eTyZ (.prod tbool tint) = false', 1),
    (NOSTORE_OLD, NOSTORE_NEW, 1),
    ('theorem ctlA_nostore : S2BT.checkT Γz [true] (eTyA 0 0) zvTr = true',
     'theorem ctlZ_nostore : S2BT.checkT Γz [true] eTyZ zvTr = true', 1),
    ('/-- TA5:', '/-- ZT5:', 1),
    ('theorem ownA_untracked : checkT Γz [false] (eTyA 0 0) zvTr = true',
     'theorem ownZ_untracked : checkT Γz [false] eTyZ zvTr = true', 1),
    ('/-- TA6:', '/-- ZT6:', 1),
    ('theorem av_wfB (adler len : Int) : Tm.wfB 1 (eTyA adler len) = true', 'theorem zv_wfB : Tm.wfB 1 eTyZ = true', 1),
    ('theorem av_fnOk (adler len : Int) : Tm.fnOk (eTyA adler len) = true', 'theorem zv_fnOk : Tm.fnOk eTyZ = true', 1),
] + [('#print axioms Brownfield.S2BS.' + a, '#print axioms Brownfield.S2BS.' + b, 1) for a, b in (
    # the print lines hold QUALIFIED names, which a word rename never matches (no `.` may precede it)
    ('lift_tyA', 'lift_tyZ'), ('av_typedB', 'zv_typedB'), ('ctlA_untyped', 'ctlZ_untyped'), ('ctlA_pair', 'ctlZ_pair'),
    ('ctlA_nostore', 'ctlZ_nostore'), ('ownA_untracked', 'ownZ_untracked'), ('av_wfB', 'zv_wfB'), ('av_fnOk', 'zv_fnOk'))]
# nothing of adler's may survive in the output's code or prose (regexes); 'D6' itself only in control (b)'s docstring, once
RESIDUE = [r'AV\.', 'eAv', 'eTyA', 'avArg', 'avTa', 'avTr', 'Γa', r'\badler\b', r'\blen\b', r'\bTA\d', 'ctlA', 'ownA', r'\bav_',
           'tl_adler', 'block 30', 'retval', '35 loads', r'\.letOp']


def main(argv):
    s = open(SRC, encoding='utf-8').read()
    counts = []
    for old, new, cnt in REPS:
        if old.startswith('w:'):
            pat = r"(?<![A-Za-z0-9_'.])%s(?![A-Za-z0-9_'!?])" % re.escape(old[2:])
            n = len(re.findall(pat, s))
            counts.append(n)
            if n != cnt:
                print('mk_cares_size_typed: REFUSED, %r occurs %d times, not %d' % (old, n, cnt), file=sys.stderr)
                return 2
            s = re.sub(pat, new, s)
        else:
            n = s.count(old)
            counts.append(n)
            if n != cnt:
                print('mk_cares_size_typed: REFUSED, %r occurs %d times, not %d' % (old[:60], n, cnt), file=sys.stderr)
                return 2
            s = s.replace(old, new)
    left = [r for r in RESIDUE if re.search(r, s)]
    if s.count('D6') != 1 or "D6's `prod tbool tint`" not in s:
        left.append('D6 (%d)' % s.count('D6'))
    if left:
        print('mk_cares_size_typed: REFUSED, residue %s' % left, file=sys.stderr)
        return 2
    out = argv[argv.index('--dry-run') + 1] if '--dry-run' in argv else DST
    with open(out, 'x', encoding='utf-8') as f:
        f.write(s)
    print('wrote %s (%d lines, %d B; %d replacements applied, %d occurrences)' % (
        os.path.relpath(out, ROOT) if out == DST else out, s.count('\n'), len(s.encode('utf-8')), len(REPS), sum(counts)))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
