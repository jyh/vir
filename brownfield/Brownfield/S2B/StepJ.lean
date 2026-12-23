/-
  STATUS-vir row 736 (PREDICTIONS-STEPJ): the steppers learn T's `--poison-join` statement
  `letE (ite (0 ≤ v ≤ 255) (ret 0) (letE (ret k) (load [var 0, −1]; ret 0))) rest`. Generic; names no program.
  - `Brownfield.SJ.letIteT_rule`: row 734's rule (GreenCaresSizeCvJ), restated here so a stepper can name it;
  - `Brownfield.SR.srcR_pj`: SrcRJ's `srcR_letE` + `srcR_iteB` + `pj_head_ret`, packaged: the statement is in range when its
    test atom is, its else arm is, and the rest at 0 is;
  - `vstepVJ`/`vrunVJ`: `vstepV`, then `letIteT_rule` with the test closed by `vstepV`'s own `simp … <;> vomega` over the
    CONTEXT (the byte facts at the read's address must be there: a stepper cannot invent an address);
  - `vstepRSNJ`/`vrunRSNJ`: `vstepRSN`, then `srcR_pj`, then `srcR_ret` for a returning leaf.
-/
import Brownfield.StepperV
import Brownfield.S2B.SrcRN
import Brownfield.S2B.SrcRJ

namespace Brownfield.SJ
open VIRC VIRL1 VIRL2 Brownfield

theorem letIteT_rule {P : Assn} {τ : Ty₂} {a : Atom₂} {e rest : Tm₂} {Q : Atom₂ → Assn} {c : Const}
    (ha : Atom.eval a = some (.const c)) (hb : S₂.toBool c = some true)
    (h : Triple P (rest.subst 0 (.const (.int 0))) Q) :
    Triple P (.letE τ (.ite a (.ret (.const (.int 0))) e) rest) Q :=
  letE_rule (Q := fun v σ => v = .const (.int 0) ∧ P σ)
    (ite_true_rule ha hb (ret_rule' rfl (fun σ hσ => ⟨rfl, hσ⟩)))
    (fun v σ σf hv hd hwf => by obtain ⟨rfl, hP⟩ := hv; exact h σ σf hP hd hwf)

end Brownfield.SJ

namespace Brownfield.SR
open VIRC VIRL1 VIRL2 Brownfield

theorem srcR_pj {τ τ₁ τ₂ : Ty₂} {c k : Atom₂} {rest : Tm₂} {σ : Store} (hc : Atom.InR₂ c)
    (helse : SrcInRange (.letE τ₁ (.ret k) (.letOp .load [.var 0, .const (.int (-1))] τ₂ (.ret (.const (.int 0)))), σ))
    (hrest : SrcInRange (rest.subst 0 (.const (.int 0)), σ)) :
    SrcInRange (.letE τ (.ite c (.ret (.const (.int 0)))
      (.letE τ₁ (.ret k) (.letOp .load [.var 0, .const (.int (-1))] τ₂ (.ret (.const (.int 0)))))) rest, σ) :=
  srcR_letE (Brownfield.SRS.srcR_iteB hc (srcR_ret (inR_of_noPrim rfl)) helse)
    (fun a v σ' hs hv => by obtain ⟨rfl, rfl⟩ := pj_head_ret hs; cases hv; exact hrest)

end Brownfield.SR

namespace Brownfield
open VIRC VIRL1 VIRL2

macro "vstepVJ" : tactic => `(tactic| first
  | vstepV
  | (refine Brownfield.SJ.letIteT_rule rfl ?_ ?_; (simp [S₂, Const.toBool, Const.ofL1] <;> vomega)))

syntax "vrunVJ " ident : tactic
macro_rules
  | `(tactic| vrunVJ $h) => `(tactic| ((try vnorm $h); repeat (any_goals (vstepVJ; try vnorm $h))))

macro "vstepRSNJ" : tactic => `(tactic| first
  | vstepRSN
  | refine Brownfield.SR.srcR_pj (by hinr [Atom.InR₂]) ?_ ?_
  | exact Brownfield.SR.srcR_ret (Brownfield.SR.inR_of_noPrim rfl))

syntax "vrunRSNJ " ident : tactic
macro_rules
  | `(tactic| vrunRSNJ $h) => `(tactic| ((try vnorm $h); repeat (any_goals (vstepRSNJ; try vnorm $h))))

end Brownfield

#print axioms Brownfield.SJ.letIteT_rule
#print axioms Brownfield.SR.srcR_pj
