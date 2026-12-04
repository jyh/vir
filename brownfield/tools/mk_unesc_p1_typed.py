#!/usr/bin/env python3
"""mk_unesc_p1_typed.py — STATUS-vir row 705 stage 1 (PREDICTIONS-SUDO-P1-TYPED): write p1's TypingB instance, never by hand.

usage: python3 -I tools/mk_unesc_p1_typed.py [--dry-run]     (any cwd; paths are taken from this file's location)

Brownfield/S2B/TypedUp.lean is Brownfield/S2B/TypedUv.lean (row 586 stage 1, D6's instance) under COUNTED replacements: each one
names its expected count and the tool refuses (rc 2) if the count differs, so a replacement that fires too often or not at all is
seen. Names are replaced at word boundaries. Nothing else changes. The output must not exist (opened 'x').
"""
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SRC = os.path.join(ROOT, 'Brownfield', 'S2B', 'TypedUv.lean')
OUT = os.path.join(ROOT, 'Brownfield', 'S2B', 'TypedUp.lean')

HDR_OLD = """  STATUS-vir row 586 stage 1 (PREDICTIONS-SUDO-D6-TYPED TU1, TU3–TU6): a TypingB derivation for D6's cap-var term (sudo's FIXED
  unescape loop over packed arguments), by TypedS's store-capable checker, reused unchanged. `raiseT` annotates every binder `tunit`,
  so the lifted term is re-annotated by TypedCv's `retypeT` first; the checker then types it by kernel evaluation. TypedSv's
  instance section, re-aimed: two `ofInt .w64` binds (size, k) before the fix, and a POINTER result `prod tbool tint`."""
HDR_NEW = """  STATUS-vir row 705 stage 1 (PREDICTIONS-SUDO-P1-TYPED TP1, TP3–TP6): a TypingB derivation for p1's cap-var term (sudo 1.9.5p1's
  VULNERABLE unescape loop over packed arguments), by TypedS's store-capable checker, reused unchanged. `raiseT` annotates every
  binder `tunit`, so the lifted term is re-annotated by TypedCv's `retypeT` first; the checker then types it by kernel evaluation.
  TypedUv's instance (row 586, D6), names changed by tools/mk_unesc_p1_typed.py: two `ofInt .w64` binds (size, k) before the fix,
  and a POINTER result `prod tbool tint`."""
RET_OLD = """Its result type is a POINTER: block 18 returns `pair (bool false) (int 0)`
  (NULL) or `pair (bool true) o`, an offset into user_args."""
RET_NEW = """Its result type is a POINTER: block 12 (for.end, the default) returns
  `pair (bool true) (int 0)`, user_args itself, on both of its branches (p1 has no NULL return)."""

# (old, new, expected count): literal blocks first, then names at word boundaries
LITERAL = [(HDR_OLD, HDR_NEW, 1), (RET_OLD, RET_NEW, 1),
           ('import Brownfield.UnescD6CvProbe', 'import Brownfield.UnescD6P1CvProbe', 1)]
# expected counts DERIVED by script over TypedUv.lean after the literal blocks (never typed); a qualified name in a `#print` line
# counts (the boundary allows a preceding `.`)
NAMES = [('UV.eUv', 'UP.eUp', 3), ('tl_unesc_packed_fixed_mcv', 'tl_unesc_packed_mcv', 1), ('Γu', 'Γp', 8),
         ('uvArg', 'upArg', 2), ('uvTa', 'upTa', 2), ('uvTr', 'upTr', 6), ('eTyU', 'eTyUp', 8),
         ('lift_tyU', 'lift_tyUp', 2), ('uv_typedB', 'up_typedB', 2), ('ctlU_untyped', 'ctlUp_untyped', 2),
         ('ctlU_bits', 'ctlUp_bits', 2), ('ctlU_nostore', 'ctlUp_nostore', 2), ('ownU_untracked', 'ownUp_untracked', 2),
         ('uv_wfB', 'up_wfB', 2), ('uv_fnOk', 'up_fnOk', 2),
         ('TU1', 'TP1', 1), ('TU3', 'TP3', 1), ('TU4', 'TP4', 3), ('TU5', 'TP5', 1), ('TU6', 'TP6', 1)]


def word(name):
    return r"(?<![A-Za-z0-9_'₀-₉])%s(?![A-Za-z0-9_'!?₀-₉])" % re.escape(name)


def main(argv):
    s = open(SRC, encoding='utf-8').read()
    bad = []
    for old, new, n in LITERAL:
        c = s.count(old)
        if c != n:
            bad.append('literal %r: %d (expected %d)' % (old[:40], c, n))
        s = s.replace(old, new)
    for old, new, n in NAMES:
        s, c = re.subn(word(old), new, s)
        if c != n:
            bad.append('%s: %d (expected %d)' % (old, c, n))
    for old, _, _ in NAMES:
        if re.search(word(old), s):
            bad.append('%s survives' % old)
    if bad:
        print('mk_unesc_p1_typed: REFUSED, ' + '; '.join(bad), file=sys.stderr)
        return 2
    print('replacements: ' + ' '.join('%s=%d' % (o, n) for o, _, n in NAMES) + ' (+3 literal blocks)')
    print('lines %d, bytes %d' % (s.count('\n'), len(s.encode('utf-8'))))
    if '--dry-run' in argv:
        print('DRY RUN: nothing written')
        return 0
    with open(OUT, 'x', encoding='utf-8') as f:
        f.write(s)
    print('wrote %s' % os.path.relpath(OUT, ROOT))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
