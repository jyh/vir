/-
  STATUS-vir row 995, control FX4 (PREDICTIONS-FIELD-READS-ALL): the converse of `opt_run` is FALSE. The program returns the first word of a slice of five.
  In an environment of one word the old program has no next step: it is stuck. The program after the pass reads one word, and answers.
  So the pass is proved in one direction: it needs the old program's run to exist. For the programs of the layer row 991 proves that it does.
-/
import Brownfield.FieldReads

namespace Brownfield.FR.Control
open VIRC

def c₁ : WCode := .ret (.take 1 (.slice 0 5))

theorem c₁_opt : optC c₁ = .ret (.slice 0 1) := rfl

theorem c₁_stuck (a : W) (m : WMem) : stepW [] (.run c₁ [a] [], m) = none := rfl

theorem c₁_answers (a : W) (m : WMem) : WN (optT []) 1 (.run (optC c₁) [a] [], m) (.done [a], m) := .step rfl (.refl _)

/-- **opt_strict.** A run of the new program need not be a run of the old one. -/
theorem opt_strict : ¬ ∀ (c : WCode) (ρ ws : List W) (m : WMem) (k : Nat),
    WN (optT []) k (.run (optC c) ρ [], m) (.done ws, m) → WN [] k (.run c ρ [], m) (.done ws, m) := by
  intro h
  have h1 := h c₁ [0] [0] (fun _ => 0) 1 (c₁_answers 0 _)
  cases h1 with
  | step hs _ => rw [c₁_stuck] at hs; cases hs

end Brownfield.FR.Control

#print axioms Brownfield.FR.Control.opt_strict
