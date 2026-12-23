/-
  BROWNFIELD, STATUS-vir row 473 (the brief's refuter pass, HIGH 1): SAFETY carried to S1. `green_s1` carried only a finishing run's
  result. `s1_nostick` is generic: if no L2 run of a C2 program faults and every reached `ret` evaluates, then every stuck state the S1
  run of its lowering reaches is a `done` state. It uses `src_classify` (the L2 run goes past n, or stops at k ≤ n), `sim_n` through
  `s1_refines`' divergence clause, `IRN.det_stuck` and `s1_refines`' finishing clause. `green_nostick` instantiates it with `green`, so
  T's term for sum_copy, under the contract and in any frame, never reaches S1's fault state.
-/
import Brownfield.Green
import VIRC.Converse

namespace Brownfield
open VIRC VIRL1 VIRL2

theorem IRN.from_done : ∀ {k : Nat} {v : Val} {σ : Store} {t : St × Store}, IRN k (.done v, σ) t → t = (.done v, σ)
  | _, _, _, _, .refl _ => rfl
  | _, _, _, _, .step h _ => by simp [stepIR] at h

theorem s1_nostick (e : Tm₂) (hok : Fragment.ok e = true) (σ : Store)
    (hnf : ∀ c, Steps₂ (e, σ) c → ¬ Faults c)
    (hret : ∀ a σ', Steps₂ (e, σ) (.ret a, σ') → ∃ v, Atom.eval a = some v) :
    ∀ n t, IRN n (.run (lowerT e) [] [], σ) t → stepIR t = none → ∃ v σ', t = (.done v, σ') := by
  intro n t hn hst
  obtain ⟨-, hdone, -, hdiv⟩ := s1_refines e hok σ
  rcases src_classify (e, σ) (n + 1) with ⟨c', hc'⟩ | ⟨k, c', -, hc', hns⟩
  · obtain ⟨m, I, hm, hI⟩ := hdiv (n + 1) c' hc'
    have := (IRN.det_stuck hn hst hI).1
    omega
  · by_cases hterm : c'.1.IsTerminal
    · obtain ⟨tm, σc⟩ := c'
      have hsteps := SrcN.to_steps hc'
      cases tm
      case ret a =>
        obtain ⟨w, hw⟩ := hret a σc hsteps
        obtain ⟨m, hm⟩ := hdone a σc w hsteps hw
        obtain ⟨-, hrest⟩ := IRN.det_stuck hn hst hm
        exact ⟨_, _, IRN.from_done hrest⟩
      all_goals simp [Tm.IsTerminal] at hterm
    · exact absurd ⟨hterm, hns⟩ (hnf _ (SrcN.to_steps hc'))

/-- Row 473: under `green`'s contract, in any frame, the S1 run of T's term for sum_copy never reaches a stuck state other than `done`. -/
theorem green_nostick (p n : Int) (L : Nat) (f : Int → Int) (hL : min n 16 ≤ L) (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 255)
    (σ σf : Store) (hσ : RegionAt p L f σ) (hd : Store.Disj σ σf) (hwf : Store.WF (σ ⊎ σf)) :
    ∀ k t, IRN k (.run (t_sumcopy p n) [] [], σ ⊎ σf) t → stepIR t = none → ∃ v σ', t = (.done v, σ') := by
  obtain ⟨hsafe, hpost⟩ := green p n L f hL hf σ σf hσ hd hwf
  have h := s1_nostick (eSum p n) (frag_sum p n) (σ ⊎ σf) hsafe
    (fun a σ' hs => let ⟨v, _, hv, _⟩ := hpost a σ' hs; ⟨v, hv⟩)
  rw [lift_sum] at h
  exact h

end Brownfield

#print axioms Brownfield.s1_nostick
#print axioms Brownfield.green_nostick
