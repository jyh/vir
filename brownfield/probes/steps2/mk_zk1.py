#!/usr/bin/env python3
"""Row 1024, PRICE-STEPS-Z-K item 2 (Z-LOAD at an offset), applied to Brownfield/StepsCheckZK.lean IN PLACE by counted
replacements (its control probes/steps2/ZKItem2.lean went red first, at B only: bf-1316). The rule: the cell words `cz`, `zw` and
the truth value `zt n` carry the offset c of their load, and mean "if Z <= c + 1" where they meant "if Z <= 1". Z-LOAD gives
`cz c` for a load at the index plus c >= 0, where c = 0 (ZP gives Z >= 1) or the box already has Z >= c + 1; then Z <= c + 1 means
Z = c + 1, and the zero is the loaded cell. Z-TEST: where a `zt n c` test came out as n, Z <= c + 1 is false, so Z >= c + 2.
At c = 0 every arm is the old one. The proofs change in the same places only: notZ_sound's, mopZ_sound's three Z-TEST bullets,
refineZ_sound's zt arm (the bound c + 2), ldZ_sound (Z = c + 1 from either side of the new condition).
Usage (from brownfield/): python3 -I -B probes/steps2/mk_zk1.py   (refuses unless every replacement count holds; writes in place)"""
import sys

P = 'Brownfield/StepsCheckZK.lean'
t = open(P, encoding='utf-8').read()


def rep(old, new, n, name):
    global t
    c = t.count(old)
    if c != n:
        sys.exit(f'REFUSED {name}: {old[:70]!r} occurs {c} times, expected {n}')
    t = t.replace(old, new)


rep('`cz`: a src cell loaded at\n    the index, whose low byte is 0 if Z ≤ 1 (Z-LOAD). `zw`: a word that is 0 if Z ≤ 1. `zt n`: a truth value that is `!n` if\n'
    '    Z ≤ 1. -/',
    '`cz c`: a src cell loaded at\n    the index plus c, whose low byte is 0 if Z ≤ c + 1 (Z-LOAD). `zw c`: a word that is 0 if Z ≤ c + 1. `zt n c`: a truth\n'
    '    value that is `!n` if Z ≤ c + 1 (row 1024, PRICE-STEPS-Z-K item 2: the offset c; at c = 0 the old forms). -/', 1, 'AVZ doc')
rep('  | cz\n  | zw\n  | zt (n : Bool)\n', '  | cz (c : Nat)\n  | zw (c : Nat)\n  | zt (n : Bool) (c : Nat)\n', 1, 'AVZ')
rep('  | .cz, w => p.Z ≤ 1 → Z8 w\n  | .zw, w => p.Z ≤ 1 → w = 0\n  | .zt n, w => p.Z ≤ 1 → w = boolW (!n)\n',
    '  | .cz c, w => p.Z ≤ c + 1 → Z8 w\n  | .zw c, w => p.Z ≤ c + 1 → w = 0\n  | .zt n c, w => p.Z ≤ c + 1 → w = boolW (!n)\n', 1, 'Holds')
rep('  | .zt n => .zt (!n)\n', '  | .zt n c => .zt (!n) c\n', 1, 'notZ')
rep('  | .ofInt .w8, [.cz] => .zw\n  | .sext .p8_32, [.zw] => .zw\n  | .cmp .eq _, [.zw, .con c] => if c = 0 then .zt false else .top\n',
    '  | .ofInt .w8, [.cz c] => .zw c\n  | .sext .p8_32, [.zw c] => .zw c\n  | .cmp .eq _, [.zw c, .con d] => if d = 0 then .zt false c else .top\n',
    1, 'mopZ')
rep('Z-TEST (if `ztest`): where a `zt n` test came out as n, Z ≤ 1 is false, so Z ≥ 2. -/',
    'Z-TEST (if `ztest`): where a `zt n c` test came out as n, Z ≤ c + 1 is false, so Z ≥ c + 2. -/', 1, 'refineZ doc')
rep('  | .zt n => if ztest && (t == n) then B.set true (max B.yl 2) B.yh else B\n',
    '  | .zt n c => if ztest && (t == n) then B.set true (max B.yl (c + 2)) B.yh else B\n', 1, 'refineZ')
rep('at the index itself,\n    where x ≤ zx on the whole box, yields a cell whose low byte is 0 if Z ≤ 1. -/',
    'at the index plus c ≥ 0,\n    where x ≤ zx on the whole box and c = 0 or the box has Z ≥ c + 1, yields a cell whose low byte is 0 if Z ≤ c + 1. -/',
    1, 'ldZ doc')
rep('  | .base, .len, some c => if c = 0 ∧ (B.xh : Int) ≤ zx then .cz else .top\n',
    '  | .base, .len, some c => if 0 ≤ c ∧ (c = 0 ∨ c.toNat + 1 ≤ B.yl) ∧ (B.xh : Int) ≤ zx then .cz c.toNat else .top\n', 1, 'ldZ')
# notZ_sound
rep('  | zt n =>\n    have h\' : p.Z ≤ 1 → w = boolW (!n) := h\n    show p.Z ≤ 1 → 1 - w = boolW (!!n)\n',
    '  | zt n c =>\n    have h\' : p.Z ≤ c + 1 → w = boolW (!n) := h\n    show p.Z ≤ c + 1 → 1 - w = boolW (!!n)\n', 1, 'notZ_sound')
# mopZ_sound, the three Z-TEST bullets
rep("        have h1' : p.Z ≤ 1 → Z8 y := h1\n", "        have h1' : p.Z ≤ _ + 1 → Z8 y := h1\n", 1, 'mopZ_sound 1 h')
rep('        show p.Z ≤ 1 → BitVec.setWidth 64 (BitVec.ofInt 8 y.toInt) = 0\n',
    '        show p.Z ≤ _ + 1 → BitVec.setWidth 64 (BitVec.ofInt 8 y.toInt) = 0\n', 1, 'mopZ_sound 1 show')
rep("    have h1' : p.Z ≤ 1 → y = 0 := h1\n", "    have h1' : p.Z ≤ _ + 1 → y = 0 := h1\n", 2, 'mopZ_sound 2 and 3 h (4 and 6 spaces)')
rep('    show p.Z ≤ 1 → BitVec.setWidth 64 (BitVec.signExtend 32 (BitVec.setWidth 8 y)) = 0\n',
    '    show p.Z ≤ _ + 1 → BitVec.setWidth 64 (BitVec.signExtend 32 (BitVec.setWidth 8 y)) = 0\n', 1, 'mopZ_sound 2 show')
rep('      show p.Z ≤ 1 → boolW (VIRL2.Cmp.ap .eq _ _) = boolW (!false)\n',
    '      show p.Z ≤ _ + 1 → boolW (VIRL2.Cmp.ap .eq _ _) = boolW (!false)\n', 1, 'mopZ_sound 3 show')
# refineZ_sound, the zt arm
rep('  | zt n =>\n    have h1 : p.Z ≤ 1 → boolW t = boolW (!n) := h\n',
    '  | zt n c =>\n    have h1 : p.Z ≤ c + 1 → boolW t = boolW (!n) := h\n', 1, 'refineZ_sound h')
rep('      have h2 : ¬ p.Z ≤ 1 := fun hz => by\n', '      have h2 : ¬ p.Z ≤ c + 1 := fun hz => by\n', 1, 'refineZ_sound h2')
# ldZ_sound
rep('''    · rename_i h0
      obtain ⟨rfl, hxz⟩ := h0
      have hbw : bw = p.b := hb
      subst hbw
      have hi' := ioff_sound hc hi hz
      have g2 := hB.2.1
      have hzp := hZ (by omega)
      unfold ZP at hzp
      obtain ⟨hz1, -, -, h8, -⟩ := hzp
      show p.Z ≤ 1 → Z8 (m (cellAddr p.b iw))
      intro hz2
''', '''    · rename_i h0
      obtain ⟨hc0, hcz, hxz⟩ := h0
      have hbw : bw = p.b := hb
      subst hbw
      have hi' := ioff_sound hc hi hz
      have g2 := hB.2.1
      have hzp := hZ (by omega)
      unfold ZP at hzp
      obtain ⟨hz1, -, -, h8, -⟩ := hzp
      show p.Z ≤ c.toNat + 1 → Z8 (m (cellAddr p.b iw))
      intro hz2
      have hct : ((c.toNat : Nat) : Int) = c := Int.toNat_of_nonneg hc0
      have hzc : p.Z = c.toNat + 1 := by
        have := hB.2.2.1
        rcases hcz with h | h <;> omega
''', 1, 'ldZ_sound')
left = [s for s in ('p.Z ≤ 1 ', '.cz]', '.zw]', '[.zw,', 'max B.yl 2)') if s in t]
if left:
    sys.exit(f'REFUSED: old forms left: {left}')
open(P, 'w', encoding='utf-8').write(t)
print(f'wrote {P} in place: {t.count(chr(10))} lines')
