/-
  STATUS-vir row 1032 (PREDICTIONS-STEPS-UNESC-Z.md, UZ1 to UZ3): why StepsCheckZK (Brownfield.NSZK) cannot close the unescape
  loop's edge 16 -> 1, which passes the index plus 1 and x less 1 (logs/bf-1270.log, label 16, both paths).
  `zcall_i_refuses`: Z-CALL (i) refuses an index offset of 1 on any box whose z low is at most 1.
  `zcall_ii_refuses`: Z-CALL (ii) refuses x less 1 on any box whose x low is at most 1, for any callee threshold ≥ 0.
  `zcall_i_two`: the same call shape on a box with z low 2 is accepted, so the z low is what refuses, not the instance.
  Label 16 is reached with (x, Z) = (1, 1) on the input k = 1, from one NUL byte (the page's counterexample), so its box has
  z low ≤ 1 and x low ≤ 1.
-/
import Brownfield.StepsCheckZK

namespace Brownfield.UnescZWhyNot
open VIRC S3 K7 Brownfield.NS Brownfield.NS2 Brownfield.NSZK

/-- UZ1. -/
theorem zcall_i_refuses (e : EntZ) (zx : Int) (ws : List AVZ) (B : Box) (a rx rz s : Nat)
    (hi : ioff false (avZ ws e.pi) = some 1) (hB : B.yl ≤ 1) : modeI e false zx ws B a rx rz s = false := by
  have h2 : decide ((1 : Int).toNat + 1 ≤ max 1 B.yl) = false := by
    rw [decide_eq_false_iff_not]
    have h1 : (1 : Int).toNat = 1 := rfl
    omega
  unfold modeI
  rw [hi]
  first
  | (simp only [h2, Bool.and_false, Bool.false_and]; done)
  | simp [h2]

/-- UZ2. -/
theorem zcall_ii_refuses (c : W) (B : Box) (ezx : Int) (hc : ((0 : W) - c).toNat = 1) (hx : B.xl ≤ 1) (hz : 0 ≤ ezx) :
    neverZ (.lin c) B ezx = false := by
  simp only [neverZ]
  rw [hc, decide_eq_false_iff_not]
  omega

/-- UZ3: words with the index at position 6 as the index plus 1, the src length and base at 11 and 10, the dst base and length
    at 8 and 9, x a constant 1 at position 4; the callee's claim with z low 1; the caller's box z low 2. -/
def ws3 : List AVZ :=
  [.con 1, .top, .top, .top, .con 1, .top, .idx 1, .top, .dbase, .dlen, .base, .len, .top, .top]

def e3 : EntZ :=
  { px := 4, pi := 6, pl := 11, pb := 10, pdb := 8, pdl := 9, zi := false, zx := 2 ^ 64, a := 0, rx := 0, rz := 1,
    B := { xl := 0, xh := 2 ^ 32, yl := 1, yh := 2 ^ 32 } }

theorem zcall_i_two :
    modeI e3 false (2 ^ 64) ws3 { xl := 1, xh := 2 ^ 32, yl := 2, yh := 2 ^ 32 } 0 0 1 0 = true := by
  decide

#print axioms zcall_i_refuses
#print axioms zcall_ii_refuses
#print axioms zcall_i_two

end Brownfield.UnescZWhyNot
