/-
  STATUS-vir row 534 stage 5 (PREDICTIONS-ADLER-VALUE-5 VE1): VALUE carried to S1. `s1_nostick` (NoStick.lean) carries safety;
  this is its proof, keeping a postcondition on the returned value through `s1_refines`' finishing clause, which already carries
  `valOf w`. GENERIC: no program is named.
-/
import Brownfield.NoStick

namespace Brownfield
open VIRC VIRL1 VIRL2

/-- If no L2 run faults and every reached `ret a` evaluates to a w with P w, then every stuck state of the S1 run of the
  lowering is `done (valOf w)` for some w with P w. -/
theorem s1_value (e : Tm₂) (hok : Fragment.ok e = true) (σ : Store) (P : Atom₂ → Prop)
    (hnf : ∀ c, Steps₂ (e, σ) c → ¬ Faults c)
    (hret : ∀ a σ', Steps₂ (e, σ) (.ret a, σ') → ∃ v, Atom.eval a = some v ∧ P v) :
    ∀ n t, IRN n (.run (lowerT e) [] [], σ) t → stepIR t = none → ∃ v σ', t = (.done (valOf v), σ') ∧ P v := by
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
        obtain ⟨w, hw, hP⟩ := hret a σc hsteps
        obtain ⟨m, hm⟩ := hdone a σc w hsteps hw
        obtain ⟨-, hrest⟩ := IRN.det_stuck hn hst hm
        exact ⟨w, _, IRN.from_done hrest, hP⟩
      all_goals simp [Tm.IsTerminal] at hterm
    · exact absurd ⟨hterm, hns⟩ (hnf _ (SrcN.to_steps hc'))

end Brownfield

#print axioms Brownfield.s1_value
