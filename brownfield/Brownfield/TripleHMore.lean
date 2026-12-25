/-
  STATUS-vir row 991 (PREDICTIONS-TOTAL-OF): the total twins of four rules that `TripleH.lean` (row 862) did not need. Their plain
  proofs unfold `Triple` (a pure fact is taken out of the precondition by hand), so `totalise` cannot rewrite them; `pre_pureH` does that step here.
-/
import Brownfield.TripleH
import Brownfield.S2B.StepS

namespace Brownfield.TH
open VIRC VIRL1 VIRL2 Brownfield

theorem letE_valH {P : Assn} {τ : Ty₂} {e₁ rest : Tm₂} {Q : Atom₂ → Assn} (v : Atom₂)
    (h₁ : TripleH P e₁ (fun w σ => w = v ∧ P σ)) (h₂ : TripleH P (rest.subst 0 v) Q) : TripleH P (.letE τ e₁ rest) Q :=
  letE_ruleH h₁ (fun _ => pre_pureH (fun hv => by subst hv; exact h₂))

theorem letSelT_ruleH {P : Assn} {τ : Ty₂} {a x y v : Atom₂} {rest : Tm₂} {Q : Atom₂ → Assn} {c : Const}
    (ha : Atom.eval a = some (.const c)) (hb : S₂.toBool c = some true) (hx : Atom.eval x = some v)
    (h : TripleH P (rest.subst 0 v) Q) :
    TripleH P (.letE τ (.ite a (.ret x) (.ret y)) rest) Q :=
  letE_valH v (ite_true_ruleH ha hb (ret_rule'H hx (fun _ hσ => ⟨rfl, hσ⟩))) h

theorem letSelF_ruleH {P : Assn} {τ : Ty₂} {a x y v : Atom₂} {rest : Tm₂} {Q : Atom₂ → Assn} {c : Const}
    (ha : Atom.eval a = some (.const c)) (hb : S₂.toBool c = some false) (hy : Atom.eval y = some v)
    (h : TripleH P (rest.subst 0 v) Q) :
    TripleH P (.letE τ (.ite a (.ret x) (.ret y)) rest) Q :=
  letE_valH v (ite_false_ruleH ha hb (ret_rule'H hy (fun _ hσ => ⟨rfl, hσ⟩))) h

theorem letIteF_ruleH {P : Assn} {τ : Ty₂} {a : Atom₂} {e₁ e₂ rest : Tm₂} {Q : Atom₂ → Assn} {c : Const}
    (ha : Atom.eval a = some (.const c)) (hb : S₂.toBool c = some false)
    (h₂ : TripleH P e₂ (fun v σ => v = .const (.int 0) ∧ P σ))
    (h : TripleH P (rest.subst 0 (.const (.int 0))) Q) :
    TripleH P (.letE τ (.ite a e₁ e₂) rest) Q :=
  letE_valH _ (ite_false_ruleH ha hb h₂) h

end Brownfield.TH

#print axioms Brownfield.TH.letE_valH
#print axioms Brownfield.TH.letSelT_ruleH
#print axioms Brownfield.TH.letSelF_ruleH
#print axioms Brownfield.TH.letIteF_ruleH
