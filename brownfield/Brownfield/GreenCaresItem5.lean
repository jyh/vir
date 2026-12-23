/-
  STATUS-vir row 709 step 5 (PREDICTIONS-CARES-ITEM5, ff2555f): the fix packet's ITEM 5 for c-ares CVE-2016-5180 at L2.
  On the domain, p1's writer (1.11.0, `int len`) and p2's writer (1.12.0, `size_t len`) satisfy the SAME value triple from the
  same precondition. There is no bug clause: the bug is p1's COUNT's room (step 3, RefuteCares), not its writer. The domain is
  the union of the two values' hypotheses: p2's z < 2^64 and p1's labsLt (2^31).
-/
import Brownfield.GreenCaresP1V2
import Brownfield.RefuteUnesc
import Brownfield.CaresWit

namespace Brownfield.CP
open VIRC VIRL1 VIRL2
open Brownfield.SL (NoZ)
open Brownfield.SU (PostV bsR put)
open Brownfield.CS (bv32 retC enc lab)
open Brownfield.SR (byteF)
open Brownfield.CR (bC zC LpC)

/-- IT2, ITEM 5: on the domain, the two writers' runs satisfy the SAME value triple. -/
theorem cares_item5 (q0 name z : Int) (Lq Ln : Nat) (fq fn : Int → Int)
    (hz0 : 0 ≤ z) (hzL : z < (Ln : Int)) (hzero : BitVec.ofInt 8 (fn (name + z)) = 0) (hnz : NoZ name fn z)
    (hz64 : z < 2 ^ 64) (hlab : labsLt (2 ^ 31) (bsR name fn z 0)) (hroom : z + 2 ≤ (Lq : Int)) :
    Triple (RegionAt name Ln fn ∗ RegionAt q0 Lq fq) (eCares q0 name)
        (PostV name q0 Ln Lq fn (bv32 (retC (enc (bsR name fn z 0)))) (put q0 (enc (bsR name fn z 0)).1 fq)) ∧
      Triple (RegionAt name Ln fn ∗ RegionAt q0 Lq fq) (Brownfield.CS.eCaresFixed q0 name)
        (PostV name q0 Ln Lq fn (bv32 (retC (enc (bsR name fn z 0)))) (put q0 (enc (bsR name fn z 0)).1 fq)) :=
  ⟨cares_p1_value q0 name z Lq Ln fq fn hz0 hzL hzero hnz hlab hroom,
   Brownfield.CS.cares_fixed_value q0 name z Lq Ln fq fn hz0 hzL hzero hnz hz64 hroom⟩

/-- The domain is not vacuous: at a scaled bound it fails (one label of one byte, B = 1). -/
example : ¬ labsLt 1 [97] := by simp [labsLt, lab]

/-- The census witness `\.` (a BUG name: p1's own count gives it a room of 2) is in the domain. -/
theorem labsC : labsLt (2 ^ 31) (bsR 0 (byteF bC) zC 0) := by
  have h : bsR 0 (byteF bC) zC 0 = [92, 46] := by decide
  rw [h]
  simp [labsLt, lab]

/-- The WITNESS: item 5's seven hypotheses hold together at `\.` in p2's room LpC = 4 (name at 0, q0 after its NUL). This
  typechecks only if each hypothesis is proved here, so the theorem is not vacuous, and it covers a bug name. -/
example := cares_item5 bC.length 0 zC LpC bC.length (fun _ => 0) (byteF bC) (by decide) (by decide) (by decide)
  (fun j h0 h2 => by
    have hj : j = 0 ∨ j = 1 := by have : zC = 2 := rfl; omega
    rcases hj with rfl | rfl <;> decide)
  (by decide) labsC (by decide)

end Brownfield.CP

#print axioms Brownfield.CP.cares_item5
#print axioms Brownfield.CP.labsC
