/-
  STATUS-vir row 842 (PREDICTIONS-DN-H; PRICE-MUSL-DN-0B stage H): musl v1.1.1's __dn_expand NEVER STOPS at census case T2
  (D3: the message `C0 00`, a compression pointer to itself; end 2, src 0, space 10), over the same HARDENED cap-var term as row
  841 (DnExpandJProbe's `e_v1`) and the same two-region store form (`wst2`, its precondition DERIVED from L2's op triples).
  Not a refutation: `Triple` is partial correctness, so a run that never stops satisfies every triple (PRICE-MUSL-DN-0B §1).
  The claim is stated outside Triple: every configuration the ⟶₂ run reaches has a step. Route (Brownfield/Diverge.lean): the
  IR run of the lowered term, by the kernel, has a step at 107 and is back at 107's state after 124 more (the probe bf-945
  measured both by Floyd's method; T's interpreter: its cycle from step 106, 124 steps); the cycle lemma; the link.
  Controls: the instrument says NO at the wrong start (106) and at the wrong period (123), each a TRUE kernel fact; v1.1.2, the
  fix, RETURNS -1 from the same store (its iteration counter), and so its ⟶₂ run reaches a `ret` (by S1's converse).
  ASSUMED (B1, T's ONE-REGION rule): end and src are offsets into base's region within its length; the witness meets it.
-/
import Brownfield.Diverge
import Brownfield.IRDecEq
import Brownfield.RefuteDnExpand
import Brownfield.DnExpandWitH

namespace Brownfield.DNH
open VIRC VIRL1 VIRL2
open Brownfield.DNJ (e_v1 e_v2)
open Brownfield.DNR (wst2 P2 pre2 eD retOf)
open Brownfield.DIV (never_stops_of_runIR_cycle src_never_stops)
open Brownfield.DNW

/-! ## The store and the two terms at D3 -/

theorem preD3 : P2 msgD3 destD3 bBD3 bDD3 (wst2 msgD3 destD3 bBD3 bDD3) ∧ Store.WF (wst2 msgD3 destD3 bBD3 bDD3) :=
  pre2 _ _ _ _ (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide)

theorem frag_v1D3 : Fragment.ok (eD (e_v1 endD3 srcD3 spaceD3) bBD3 bDD3) = true := by decide +kernel
theorem frag_v2D3 : Fragment.ok (eD (e_v2 endD3 srcD3 spaceD3) bBD3 bDD3) = true := by decide +kernel

/-- The start of v1.1.1's IR run at D3. -/
def s3 : St × Store := (.run (lowerT (eD (e_v1 endD3 srcD3 spaceD3) bBD3 bDD3)) [] [], wst2 msgD3 destD3 bBD3 bDD3)
/-- The start of v1.1.2's IR run at D3. -/
def s3v2 : St × Store := (.run (lowerT (eD (e_v2 endD3 srcD3 spaceD3) bBD3 bDD3)) [] [], wst2 msgD3 destD3 bBD3 bDD3)

/-! ## The IR cycle, by the kernel (K = 107, period 124 = 123 + 1; bf-945's Floyd) -/

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
/-- DH1: the run has a step at 107 (so the state there is neither `done` nor S1's fault). -/
theorem cyc_step : (stepIR (runIR 107 s3)).isSome = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
/-- DH2: 124 steps later the run is back at the state it had at 107 (the WHOLE state: code, environment, frames, store). -/
theorem cyc_eq : runIR (107 + (123 + 1)) s3 = runIR 107 s3 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
/-- DH3 (control): the instrument says NO one step earlier: the state at 106 is not on the cycle. -/
theorem cyc_not_at_106 : decide (runIR (106 + (123 + 1)) s3 = runIR 106 s3) = false := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
/-- DH3 (control): the instrument says NO at a period one short: 123 is not a period. -/
theorem cyc_not_period_123 : decide (runIR (107 + 123) s3 = runIR 107 s3) = false := by decide +kernel

/-- No state of v1.1.1's IR run at D3 lacks a step. -/
theorem ir_never_stops : ∀ n t, IRN n s3 t → stepIR t ≠ none :=
  never_stops_of_runIR_cycle s3 107 123 cyc_step cyc_eq

/-! ## The divergence theorem -/

/-- **musl v1.1.1's __dn_expand never stops from T2's two regions** (base holds `C0 00`, a compression pointer to itself; dest
  10 cells): the store meets the precondition and is well formed, and every configuration the ⟶₂ run reaches has a step, so it
  neither returns nor faults. ASSUMED (B1): end and src are offsets into base's region within its length. -/
theorem v1_diverges_D3 :
    P2 msgD3 destD3 bBD3 bDD3 (wst2 msgD3 destD3 bBD3 bDD3) ∧ Store.WF (wst2 msgD3 destD3 bBD3 bDD3) ∧
    ∀ S, Steps₂ (eD (e_v1 endD3 srcD3 spaceD3) bBD3 bDD3, wst2 msgD3 destD3 bBD3 bDD3) S → ∃ S', Step₂ S S' :=
  ⟨preD3.1, preD3.2,
    src_never_stops (eD (e_v1 endD3 srcD3 spaceD3) bBD3 bDD3) frag_v1D3 (wst2 msgD3 destD3 bBD3 bDD3) ir_never_stops⟩

/-- Corollary: no ⟶₂ run of v1.1.1 from that store reaches a `ret`. -/
theorem v1_never_returns_D3 (a : Atom₂) (σ' : Store) :
    ¬ Steps₂ (eD (e_v1 endD3 srcD3 spaceD3) bBD3 bDD3, wst2 msgD3 destD3 bBD3 bDD3) (.ret a, σ') := by
  intro h
  obtain ⟨_, hs⟩ := v1_diverges_D3.2.2 _ h
  exact no_step_ret hs

/-! ## The control: v1.1.2, the fix, returns -1 from the same store -/

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
/-- DH4: v1.1.2's IR run at D3 RETURNS -1 (bf-945: it stops at step 319; T: done at step 318, -1; native RET -1). -/
theorem v2D3_r : retOf (runIR 4000 s3v2) = some (-1) := by decide +kernel

theorem done_of_retOf {s : St × Store} {x : Int} (h : retOf s = some x) : ∃ v σ', s = (.done v, σ') := by
  obtain ⟨st, σ⟩ := s
  cases st with
  | done v => exact ⟨v, σ, rfl⟩
  | run c ρ k => simp [retOf] at h

/-- **The contrast, at the source:** v1.1.2's ⟶₂ run from the same store REACHES a `ret` (S1's converse on its finished IR
  run), where v1.1.1's never does. -/
theorem v2_returns_D3 :
    ∃ a σ', Steps₂ (eD (e_v2 endD3 srcD3 spaceD3) bBD3 bDD3, wst2 msgD3 destD3 bBD3 bDD3) (.ret a, σ') := by
  obtain ⟨v, σ', hd⟩ := done_of_retOf v2D3_r
  obtain ⟨m, hm⟩ := runIR_irn 4000 s3v2
  rw [hd] at hm
  obtain ⟨a, w, hs, -, -⟩ := s1_converse (eD (e_v2 endD3 srcD3 spaceD3) bBD3 bDD3) frag_v2D3 (wst2 msgD3 destD3 bBD3 bDD3) hm
  exact ⟨a, σ', hs⟩

end Brownfield.DNH

#print axioms Brownfield.DIV.never_stops_of_runIR_cycle
#print axioms Brownfield.DIV.src_never_stops
#print axioms Brownfield.DNH.preD3
#print axioms Brownfield.DNH.frag_v1D3
#print axioms Brownfield.DNH.frag_v2D3
#print axioms Brownfield.DNH.cyc_step
#print axioms Brownfield.DNH.cyc_eq
#print axioms Brownfield.DNH.cyc_not_at_106
#print axioms Brownfield.DNH.cyc_not_period_123
#print axioms Brownfield.DNH.v1_diverges_D3
#print axioms Brownfield.DNH.v1_never_returns_D3
#print axioms Brownfield.DNH.v2D3_r
#print axioms Brownfield.DNH.v2_returns_D3
