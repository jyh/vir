#!/usr/bin/env python3
"""mk_cares_encode_src.py — STATUS-vir row 722 cares_encode stage 3 (PREDICTIONS-CARES-ENCODE-SRC): SrcEv and SrcTypedEv, from
this row's 1.12.0 writer files (SrcFv, SrcTypedFv), never retyped.

usage: python3 -I tools/mk_cares_encode_src.py [--dry-run DIR | --derive]     (any cwd; paths from this file's location)

Each file's header comment is replaced whole; then ordered (old, new, count) replacements, `w:` marking a whole-word rename; each
must occur EXACTLY `count` times when applied, or the tool refuses (rc 2) and writes nothing. A residue check refuses any name of
the 1.12.0 writer's left. Outputs are opened 'x'.
The two writers' terms differ in len's WIDTH only (RESULTS-CARES-ENCODE-CV0 EC5): the state's len slot is `bits 32` (CP's `sC`,
`ln : BitVec 32`), block 14's `len++` is a CHECKED `chk addNsw .w32` (so f14R is REPLACED whole by cares_count's k5R shape:
SrcRW's `srcR_mopW` at every word; an overflow is a stuck run), block 16's test is `cmp slt 32` and block 18's trunc is from 32.
Every other block lemma, the three loops and their invariants are SrcFv's text.
"""
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
S2B = os.path.join(ROOT, 'Brownfield', 'S2B')

H_SRC = """/-
  STATUS-vir row 722 cares_encode stage 3 (PREDICTIONS-CARES-ENCODE-SRC WR1, WR2, WR3): c-ares 1.11.0's VULNERABLE writer's
  cap-var closed instance `eEv'` evaluates in-range atoms at EVERY configuration of its ⟶₂ run (`SrcInRange`), on every store in
  which name's region has length Ln ≤ 2⁶⁰; q0 has NO region hypothesis, and no cell value, NoZ, zero byte, room or label bound is
  assumed. The 1.12.0 writer's SrcFv, re-aimed by tools/mk_cares_encode_src.py: the same 33 blocks, three loops and invariants
  (outer 0 ≤ t ≤ m ≤ Ln by (Ln − m); count 0 ≤ p ≤ Ln by (Ln − p); copy m ≤ p ≤ Ln, 0 ≤ t ≤ p + 1 by (Ln − p)); len is a `bits 32`
  word here, and block 14's CHECKED `len++` is stepped by SrcRW's `srcR_mopW` at every word (cares_count's k5R shape), so an
  overflowing label is a stuck run and the claim needs no label bound.
-/
"""
H_TYPED = """/-
  STATUS-vir row 722 cares_encode stage 3 (PREDICTIONS-CARES-ENCODE-SRC WR4): the 1.11.0 writer's S2B instance (the typed term
  compile_refines_noovf compiles) evaluates in-range atoms at every configuration of its ⟶₂ run. Stage 3's fact about `eEv'`,
  carried across the annotations by the generic `srcInRange_transfer` and stage 2's one-`lowerT` link, as SrcTypedFv
  (tools/mk_cares_encode_src.py). No ⟶₂ lemma about the writer is added.
-/
"""
F14_NEW = """/-- Block 14 (if.end25): `len++`, a CHECKED `chk addNsw .w32` (an overflow is a stuck run), by SrcRW's `srcR_mopW` at every
  word, then block 15 (cares_count's k5R shape). -/
theorem f14R (rv : BitVec 32) (ln : BitVec 32) (t m p : Int) (b15 b31 : Bool)
    (H15 : ∀ ln' : BitVec 32, SRF R q0 name 15 rv ln' t m p b15 b31) : SRF R q0 name 14 rv ln t m p b15 b31 := by
  intro σ hσ
  refine goR 14 rfl rfl rfl ?_; vnorm FatEv_subst
  refine srcR_mopW rfl rfl (inRL_of_noPrim rfl) (fun y => ?_)
  vrunRSN FatEv_subst
  exact jR (H15 y _ (by assumption)) rfl rfl
"""
HINR_OLD = '[Brownfield.CS.sC, Brownfield.CS.bv32, Brownfield.SU.bv]'
HINR_NEW = '[Brownfield.CP.sC, Brownfield.CS.bv32]'

SRC_REPS = [
    ('import Brownfield.S2B.SrcRN\nimport Brownfield.GreenCaresFixedCv\n',
     'import Brownfield.S2B.SrcRN\nimport Brownfield.S2B.SrcRW\nimport Brownfield.GreenCaresEncCv\n', 1),
    ('namespace Brownfield.SRCE', 'namespace Brownfield.SRCW', 1), ('end Brownfield.SRCE', 'end Brownfield.SRCW', 1),
    ('#print axioms Brownfield.SRCE.', '#print axioms Brownfield.SRCW.', 11),
    ('open VIRC VIRL1 VIRL2 Brownfield Brownfield.SR Brownfield.SRS Brownfield.SRN Brownfield.FV\nopen Brownfield.CS (sC dRetC bv32)\n',
     'open VIRC VIRL1 VIRL2 Brownfield Brownfield.SR Brownfield.SRS Brownfield.SRN Brownfield.SRW Brownfield.EV\n'
     'open Brownfield.CP (sC dRetC)\nopen Brownfield.CS (bv32)\n', 1),
    (HINR_OLD, HINR_NEW, 5),
    ('/-- Block 16 (for.end): `cmp ult 64` of 63 and len,', '/-- Block 16 (for.end): `cmp slt 32` of 63 and len,', 1),
    ('w:FatFv_subst', 'FatEv_subst', 33), ('w:FatFv', 'FatEv', 11), ('w:fv_chain', 'ev_chain', 2), ('w:fv_default', 'ev_default', 1),
    ('tl_cares_encode_fixed_mcv_body', 'tl_cares_encode_mcv_body', 1),
    ('BitVec 64', 'BitVec 32', 41),
    ("rw [eFv'_eq]", "rw [eEv'_eq]", 1), ("SrcInRange (eFv' q0 name, σ)", "SrcInRange (eEv' q0 name, σ)", 1),
    ("c-ares 1.12.0's writer's closed cap-var instance", "c-ares 1.11.0's VULNERABLE writer's closed cap-var instance", 1),
    ('w:cares_fixed_cv_srcInRange', 'cares_p1_cv_srcInRange', 2),
    ('#print axioms Brownfield.SRCW.cares_fixed_cv_srcInRange', '#print axioms Brownfield.SRCW.cares_p1_cv_srcInRange', 1),
]
TYPED_REPS = [
    ('import Brownfield.S2B.SrcFv', 'import Brownfield.S2B.SrcEv', 1),
    ('import Brownfield.S2B.TransferFv', 'import Brownfield.S2B.TransferEv', 1),
    ('w:fv_srcInRange_typed', 'wv_srcInRange_typed', 1),
    ('#print axioms Brownfield.S2BS.fv_srcInRange_typed', '#print axioms Brownfield.S2BS.wv_srcInRange_typed', 1),
    ("(fv_frag_eFv' name q0) (fv_frag_typed name q0) (fv_lowerT_link name q0)",
     "(wv_frag_eEv' name q0) (wv_frag_typed name q0) (wv_lowerT_link name q0)", 1),
    ('SRCE.cares_fixed_cv_srcInRange', 'SRCW.cares_p1_cv_srcInRange', 1),
    ('w:eTyE', 'eTyW', 1),
]
RESIDUE = ['FatFv', r'\bfv_', 'SRCE', r'Brownfield\.FV', r'CS\.sC', r'SU\.bv', 'BitVec 64', 'eFv', 'cares_fixed', 'bin add 64',
           'ult 64', 'eTyE', 'GreenCaresFixed']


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


def header(s, hdr, bad, tag):
    m = re.match(r'/-\n.*?\n-/\n', s, re.S)
    if not m:
        bad.append('%s: no header block' % tag)
        return s
    return hdr + s[m.end():]


def build(derive):
    bad, outs = [], {}
    s = header(open(os.path.join(S2B, 'SrcFv.lean'), encoding='utf-8').read(), H_SRC, bad, 'SrcFv')
    m = re.search(r'/-- Block 14 \(if\.end25\).*?\n\n', s, re.S)
    k = len(re.findall(r'/-- Block 14 \(if\.end25\)', s))
    if derive:
        print('SrcFv %-40r measured %d typed %d%s' % ('f14R block (replaced whole)', k, 1, '' if k == 1 else '   <-- MISMATCH'))
    if not m or k != 1 or m.group(0).count('theorem ') != 1 or 'theorem f14R ' not in m.group(0):
        bad.append('SrcFv: the f14R block is not found exactly once')
    else:
        s = s[:m.start()] + F14_NEW + '\n' + s[m.end():]
    outs['SrcEv'] = apply('SrcFv', s, SRC_REPS, derive, bad)
    t = header(open(os.path.join(S2B, 'SrcTypedFv.lean'), encoding='utf-8').read(), H_TYPED, bad, 'SrcTypedFv')
    outs['SrcTypedEv'] = apply('SrcTypedFv', t, TYPED_REPS, derive, bad)
    for n, txt in outs.items():
        left = [r for r in RESIDUE if re.search(r, txt)]
        if left:
            bad.append('%s: residue %s' % (n, left))
    return outs, bad


def main(argv):
    derive = '--derive' in argv
    outs, bad = build(derive)
    if derive:
        print('residue/header problems: %s' % (bad or 'none'))
        return 0
    if bad:
        print('mk_cares_encode_src: REFUSED, ' + '; '.join(bad), file=sys.stderr)
        return 2
    d = argv[argv.index('--dry-run') + 1] if '--dry-run' in argv else None
    for n, t in outs.items():
        p = os.path.join(d, n + '.lean') if d else os.path.join(S2B, n + '.lean')
        with open(p, 'x', encoding='utf-8') as f:
            f.write(t)
        print('wrote %s (%d lines, %d B)' % (p, t.count('\n'), len(t.encode('utf-8'))))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
