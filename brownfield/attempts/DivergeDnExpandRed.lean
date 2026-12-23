/-
  STATUS-vir row 842, PREDICTIONS-DN-H §2 (DNH6): the REDS. Each changes a SMALL half (the heavy runs are the green's own TRUE
  facts, rewritten in first: card big-decide-split) or one hypothesis, and must give exactly ONE error at its pinned position.
-/
import Brownfield.DivergeDnExpand

namespace Brownfield.DNHR
open VIRC VIRL1 VIRL2
open Brownfield.DNR (retOf)
open Brownfield.DNH
open Brownfield.DIV (irn_iter)

-- DHR1: the step fact is read (the state at 107 claimed to have NO step).
example : (stepIR (runIR 107 s3)).isSome = false := by
  rw [cyc_step]; decide

-- DHR2: the cycle's start is read (the state at 106 claimed to be on the cycle).
example : decide (runIR (106 + (123 + 1)) s3 = runIR 106 s3) = true := by
  rw [cyc_not_at_106]; decide

-- DHR3: the period is read (123 claimed to be a period).
example : decide (runIR (107 + 123) s3 = runIR 107 s3) = true := by
  rw [cyc_not_period_123]; decide

-- DHR4: the control's value is read (v1.1.2 on D3 claimed to return 3, not -1).
example : retOf (runIR 4000 s3v2) = some 3 := by
  rw [v2D3_r]; decide

-- DHR5: the cycle lemma's `p + 1` binds. With a period q that may be 0 (`IRN 0 c c` holds of EVERY state, a stopped one
-- included), the same proof's final arithmetic has a counterexample.
example {s₀ c : St × Store} {k q : Nat} (hk : IRN k s₀ c) (hc : IRN q c c) :
    ∀ n t, IRN n s₀ t → stepIR t ≠ none := by
  intro n t hn hst
  obtain ⟨hle, -⟩ := IRN.det_stuck hn hst (irn_iter hk hc (n + 1))
  omega

end Brownfield.DNHR
