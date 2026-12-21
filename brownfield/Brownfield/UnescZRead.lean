/-
  STATUS-vir row 1032, the non-author read of WHYNOT-STEPS-UNESC-Z (PREDICTIONS-STEPS-UNESC-Z.md, addendum 1): the case the page
  left out. The page says every table's box at label 16 has z low ≤ 1. That is so only where label 16's claim assumes ZP at x = 1;
  a claim that does not may have any z low there, and Z-CALL (i) can then accept the call (`call_16_1_free`).
  `call_16_1`: whichever way the call 16 -> 1 is accepted, label 1's claim assumes ZP at no x ≥ 0. So the page's conclusion holds.
-/
import Brownfield.UnescZWhyNot

namespace Brownfield.UnescZRead
open VIRC S3 K7 Brownfield.NS Brownfield.NS2 Brownfield.NSZK Brownfield.UnescZWhyNot

/-- UR1. The call passes the index plus 1 and x less 1, from a box that holds x = 1 and, if the caller's claim assumes ZP at x = 1,
    Z = 1 (so its z low is at most 1). If Z-CALL (i) or (ii) accepts it, the callee's claim assumes ZP nowhere from x = 0 up. -/
theorem call_16_1 (e : EntZ) (zx : Int) (ws : List AVZ) (B : Box) (a rx rz s : Nat) (c : W)
    (hc : ((0 : W) - c).toNat = 1) (hv : avZ ws e.px = .lin c) (hi : ioff false (avZ ws e.pi) = some 1)
    (hl : B.xl ≤ 1) (hh : 1 ≤ B.xh) (hy : 1 ≤ zx → B.yl ≤ 1)
    (h : (modeI e false zx ws B a rx rz s || modeII e ws B a rx rz s) = true) : e.zx < 0 := by
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · by_cases hz : 1 ≤ zx
    · rw [zcall_i_refuses e zx ws B a rx rz s hi (hy hz)] at h
      exact absurd h (by decide)
    · unfold modeI at h
      rw [hi] at h
      simp only [Bool.and_eq_true] at h
      have hr : regionOk (avZ ws e.px) B zx e.zx = true := h.1.1.1.1.2
      rw [hv] at hr
      simp only [regionOk, hc, decide_eq_true_eq] at hr
      omega
  · unfold modeII at h
    simp only [Bool.and_eq_true] at h
    have hn : neverZ (avZ ws e.px) B e.zx = true := h.1.1.1.1.1
    rw [hv] at hn
    simp only [neverZ, hc, decide_eq_true_eq] at hn
    omega

/-- UR2. The case is real: where the caller assumes ZP at x = 0 only (threshold 0) and the callee nowhere (threshold -1), Z-CALL (i)
    accepts x less 1, the index plus 1, on a box that holds x = 1 and whose z low is 2. The words are `ws3`'s with x passed as x less 1. -/
def ws4 : List AVZ :=
  [.con 1, .top, .top, .top, .lin (0 - 1), .top, .idx 1, .top, .dbase, .dlen, .base, .len, .top, .top]

theorem call_16_1_free :
    modeI { e3 with zx := -1 } false 0 ws4 { xl := 1, xh := 2 ^ 32, yl := 2, yh := 2 ^ 32 } 0 0 1 0 = true := by
  decide

#print axioms call_16_1
#print axioms call_16_1_free

end Brownfield.UnescZRead
