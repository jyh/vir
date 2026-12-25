/-
  STATUS-vir row 841 (PREDICTIONS-DN-R; PRICE-MUSL-DN-0B stage R): musl v1.1.1's __dn_expand (CVE-2014-3484) REFUTED in the
  term, by RefuteUnescW's route over the HARDENED cap-var term (T at the c-ares whole's hardened intake + `--one-region
  base:end,src --ptr-eq --int-phi --live-load`: DnExpandJProbe's `e_v1`). Its closed instance substitutes Γ₀ = [CAP_dest,
  CAP_base] (index 0 first), each in turn, by the witness store's caps, and the Int arguments by the census case's. One concrete
  TWO-region store meets the precondition and the term's S1 run from it STICKS (kernel evaluation, fuel 4000), at movechk's probe
  of dest's cell 4, one past dest's four cells: the copy that writes past `space`. By `refute_of_stuck_e` no triple holds,
  whatever the postcondition. The store is built from the empty store by L2's own operations (RefuteUnescW's `regB`: an alloc at
  the base `Store.nextBase` gives, then its cells written by `store`); the precondition and well-formedness are DERIVED, never
  asserted. The bytes are generated (DnExpandWit.lean, from object-MUSL/dn_census.py's cases T1 and T6). Each run is one TRUE
  kernel fact about a small value (the verdict, or the returned Int), so a red changes only the small half (card
  big-decide-split). Controls: v1.1.2 RETURNS -1 from the same store (its room check), and both releases return 3 on T6.
  ASSUMED (B1, T's ONE-REGION rule): end and src are offsets into base's region within its length; both witnesses meet it.
-/
import Brownfield.RefuteUnescW
import Brownfield.DnExpandJProbe
import Brownfield.DnExpandWit

namespace Brownfield.DNR
open VIRC VIRL1 VIRL2
open Brownfield.SR (idx)
open Brownfield.SRW (regB regB_spec byteAt updP verdict stuckB_of_verdict)
open Brownfield.NDJ (refute_of_stuck_e)
open Brownfield.DNJ (e_v1 e_v2)
open Brownfield.DNW

/-! ## The two-region witness store and its precondition -/

/-- The witness store: the message at pB, then dest at pD, each allocated then written, in that order. -/
def wst2 (msg dest : List Int) (pB pD : Int) : Store :=
  regB dest pD (regB msg pB Store.empty)

/-- The precondition: the two regions holding exactly the witness's cells (outermost the last allocated). -/
def P2 (msg dest : List Int) (pB pD : Int) : Assn :=
  RegionAt pD dest.length (byteAt pD dest) ∗ RegionAt pB msg.length (byteAt pB msg)

/-- The precondition at `wst2`, from L2's op triples; each base is `Store.nextBase` of the store before it (hpB, hpD). -/
theorem pre2 (msg dest : List Int) (pB pD : Int)
    (hLB : 0 < msg.length) (hLD : 0 < dest.length)
    (hpB : Store.nextBase Store.empty = pB)
    (hpD : Store.nextBase (regB msg pB Store.empty) = pD)
    (hbB : ∀ iv ∈ idx 0 msg, 0 ≤ iv.1 ∧ iv.1 < (msg.length : Int))
    (hbD : ∀ iv ∈ idx 0 dest, 0 ≤ iv.1 ∧ iv.1 < (dest.length : Int))
    (hcB : ∀ i < msg.length, updP pB (fun _ => 0) (idx 0 msg) (pB + i) = byteAt pB msg (pB + i))
    (hcD : ∀ i < dest.length, updP pD (fun _ => 0) (idx 0 dest) (pD + i) = byteAt pD dest (pD + i)) :
    P2 msg dest pB pD (wst2 msg dest pB pD) ∧ Store.WF (wst2 msg dest pB pD) := by
  unfold P2 wst2
  obtain ⟨hB, wB⟩ := regB_spec msg pB Assn.emp Store.empty hLB hpB hbB hcB rfl wf_empty
  exact regB_spec dest pD _ _ hLD hpD hbD hcD (sep_emp_inv (sep_comm hB)) wB

theorem preD1 : P2 msgD1 destD1 bBD1 bDD1 (wst2 msgD1 destD1 bBD1 bDD1) ∧ Store.WF (wst2 msgD1 destD1 bBD1 bDD1) :=
  pre2 _ _ _ _ (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)

/-! ## The closed instance and its S1 runs -/

/-- The CLOSED instance of a musl term: Γ₀ = [CAP_dest, CAP_base] (index 0 first), each substituted in turn by its region's
  cap (dest by pD, then base by pB), as RefuteUnescW's `eW` does for the W twin's four. -/
def eD (t : Tm₂) (pB pD : Int) : Tm₂ :=
  (t.subst 0 (.const (.cap pD) : Atom₂)).subst 0 (.const (.cap pB) : Atom₂)

theorem frag_v1D1 : Fragment.ok (eD (e_v1 endD1 srcD1 spaceD1) bBD1 bDD1) = true := by decide +kernel

/-- The value a finished run returned (bits 32, read signed); `none` if the run has not finished. -/
def retOf (s : St × Store) : Option Int :=
  match s.1 with
  | .done (.const (.bits .w32 x)) => some x.toInt
  | _ => none

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
/-- DR2: v1.1.1 on D1 (two labels, space 4): STUCK at the load of dest's cell 4, movechk's probe of the pointer one past the
  four cells, the write past `space` that CVE-2014-3484 is (T: step 644, the same cell; native: ASan WRITE at DEST+4). -/
theorem v1D1_v : verdict (runIR 4000 (.run (lowerT (eD (e_v1 endD1 srcD1 spaceD1) bBD1 bDD1)) [] [],
    wst2 msgD1 destD1 bBD1 bDD1)) = (true, false, some (bDD1, 4)) := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
/-- DR3 (control): v1.1.2, the fix, RETURNS -1 on D1 (T: done at step 730, -1; native RET -1). -/
theorem v2D1_r : retOf (runIR 4000 (.run (lowerT (eD (e_v2 endD1 srcD1 spaceD1) bBD1 bDD1)) [] [],
    wst2 msgD1 destD1 bBD1 bDD1)) = some (-1) := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
/-- DR3 (control): v1.1.1 RETURNS 3 on D2, the plain name "a" (T: done at step 491, 3; native RET 3). -/
theorem v1D2_r : retOf (runIR 4000 (.run (lowerT (eD (e_v1 endD2 srcD2 spaceD2) bBD2 bDD2)) [] [],
    wst2 msgD2 destD2 bBD2 bDD2)) = some 3 := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
/-- DR3 (control): v1.1.2 RETURNS 3 on D2 (T: done at step 600, 3). -/
theorem v2D2_r : retOf (runIR 4000 (.run (lowerT (eD (e_v2 endD2 srcD2 spaceD2) bBD2 bDD2)) [] [],
    wst2 msgD2 destD2 bBD2 bDD2)) = some 3 := by
  decide +kernel

/-! ## The refutation: no triple holds for v1.1.1's term at D1, whatever the postcondition -/

/-- CVE-2014-3484 in the term: from the two regions holding D1 (a message of two 3-byte labels, dest of 4 cells), no
  postcondition is provable for musl v1.1.1's __dn_expand. ASSUMED (B1): end and src are offsets into base's region. -/
theorem v1_refuted_D1 (Q : Atom₂ → Assn) :
    ¬ Triple (P2 msgD1 destD1 bBD1 bDD1) (eD (e_v1 endD1 srcD1 spaceD1) bBD1 bDD1) Q :=
  refute_of_stuck_e _ _ _ frag_v1D1 preD1.1 preD1.2 4000 (stuckB_of_verdict v1D1_v) Q

end Brownfield.DNR

#print axioms Brownfield.DNR.preD1
#print axioms Brownfield.DNR.frag_v1D1
#print axioms Brownfield.DNR.v1D1_v
#print axioms Brownfield.DNR.v2D1_r
#print axioms Brownfield.DNR.v1D2_r
#print axioms Brownfield.DNR.v2D2_r
#print axioms Brownfield.DNR.v1_refuted_D1
