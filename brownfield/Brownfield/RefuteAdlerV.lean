/-
  STATUS-vir row 534 stage 5 (PREDICTIONS-ADLER-VALUE-5 VE2-VE4): the VALUE red, by row 530's route with `s1_value` in place of
  `s1_nostick`. At adler = 65530 (a0 = 65530 ≥ 65521, b0 = 0), buf = 0 holding one cell of 0, len = 1, the result WITHOUT the final
  MOD (65530 · 65536 + 65530) is refuted at L2: a triple would give, through `s1_value`, that T's own S1 run finishes with that
  value, and `adv_run`, by kernel evaluation, shows that it finishes with 9 · 65536 + 9. The control: the RIGHT spec at the same
  input is `adler_value`'s instance.
-/
import Brownfield.RefuteAdler
import Brownfield.NoStickV
import Brownfield.GreenAdlerV4

namespace Brownfield
open VIRC VIRL1 VIRL2

/-- The store `alloc 1` makes from the empty store: one cell of 0 at 0. -/
def wstore1 : Store :=
  ⟨Store.fill (Store.empty ⊎ Store.empty).H 0 0 1, (Store.empty ⊎ Store.empty).R.insert 0 1⟩

theorem opStep_alloc1 :
    opStep .alloc [.const (.int 1)] (Store.empty ⊎ Store.empty) = some (.const (.cap 0), wstore1) := rfl

/-- A finished run whose value is `bits 64 x`. -/
def doneB64 (s : St × Store) (x : BitVec 64) : Bool :=
  match s.1 with
  | .done (.const (.bits .w64 y)) => decide (y = x)
  | _ => false

theorem doneB64_spec {s : St} {σ : Store} {x : BitVec 64} (h : doneB64 (s, σ) x = true) :
    s = .done (.const (.bits .w64 x)) := by
  unfold doneB64 at h
  split at h
  · rename_i y heq
    simp only [decide_eq_true_eq] at h
    subst h
    exact heq
  · simp at h

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
/-- VE2: T's own S1 run at adler = 65530, buf = 0, len = 1 from `alloc 1`'s store finishes with 9 · 65536 + 9. -/
theorem adv_run :
    doneB64 (runIR 1000 (.run (tl_adler 65530 0 1) [] [], wstore1)) (BitVec.ofNat 64 (9 * 65536 + 9)) = true := by
  decide

/-- VE4, the control: the RIGHT spec at the same input is `adler_value`'s instance, and its value is 9 · 65536 + 9. -/
example : Triple (RegionAt 0 1 (fun _ => 0)) (eAdler 65530 0 1)
    (PostV 0 1 (fun _ => 0) (BitVec.ofNat 64 (adlerVal (BitVec.ofInt 64 65530).toNat (fun _ => 0) 0 1))) :=
  adler_value 65530 0 1 (fun _ => 0) 1 (by decide) (Nat.le_refl 1) (fun _ => by decide)
example : adlerVal (BitVec.ofInt 64 65530).toNat (fun _ => 0) 0 1 = 9 * 65536 + 9 := by decide

/-- VE3: the value WITHOUT the final MOD is refuted at L2 by T's own run. -/
theorem adler_value_refuted :
    ¬ Triple (RegionAt 0 1 (fun _ => 0)) (eAdler 65530 0 1)
      (PostV 0 1 (fun _ => 0) (BitVec.ofNat 64 (65530 * 65536 + 65530))) := by
  intro htr
  obtain ⟨v, σq, hop, hd, hwf, p, hv, hreg⟩ :=
    alloc_axiom 1 (by decide) Store.empty Store.empty rfl (disj_empty_left _) (by rw [store_empty_union_right]; exact wf_empty)
  rw [opStep_alloc1] at hop
  obtain ⟨hv0, hσ⟩ := Prod.mk.inj (Option.some.inj hop)
  subst hv
  obtain rfl : p = 0 := by cases hv0; rfl
  obtain ⟨hsafe, hpost⟩ := htr σq Store.empty hreg hd hwf
  have hval := s1_value (eAdler 65530 0 1) (frag_adler 65530 0 1) (σq ⊎ Store.empty)
    (fun w => w = bv (BitVec.ofNat 64 (65530 * 65536 + 65530))) hsafe
    (fun a σ' hs => let ⟨w, _, hw, _, _, _, hQ⟩ := hpost a σ' hs; ⟨w, hw, hQ.1⟩)
  rw [lift_adler, ← hσ] at hval
  obtain ⟨m, hm⟩ := runIR_irn 1000 (.run (tl_adler 65530 0 1) [] [], wstore1)
  have hrun := adv_run
  generalize runIR 1000 (.run (tl_adler 65530 0 1) [] [], wstore1) = T at hrun hm
  obtain ⟨s, σT⟩ := T
  have hs := doneB64_spec hrun
  subst hs
  obtain ⟨w, σ', heq, hw⟩ := hval m _ hm (by simp [stepIR])
  subst hw
  have hx := congrArg (fun t : St × Store => match t.1 with | .done (.const (.bits _ y)) => y.toNat | _ => 0) heq
  simp [valOf, bv, Width.n] at hx

end Brownfield

#print axioms Brownfield.adv_run
#print axioms Brownfield.adler_value_refuted
