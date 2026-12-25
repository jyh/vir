/-
  STATUS-vir row 792 S3b (PREDICTIONS-CARES-WHOLE-S3B): an LLVM `select`, stepped when the context decides it. Generic; names no
  program. T writes `x = select c, a, b` as `letE (ite c (ret a) (ret b)) rest`. Neither a probe rule applies (letIteT's true arm
  is `ret (int 0)`, letIteF's false arm must return `int 0`), and a value proof meets one wherever the C has `c ? a : b`
  (cares_whole_s3_census.py, its second run: 4 in the whole's b4 and b52, each on max_udp_size ≠ 0).
  - `letSelT_rule`/`letSelF_rule`: the select's test decided TRUE/FALSE by the context; the rest runs with the chosen arm's value;
  - `vstepVWS h`/`vrunVWS h`: `vstepVWF h`, then these two, the test closed by `simp … <;> vomega` (a select the context cannot
    decide stops the run, as a value branch does).
-/
import Brownfield.S2B.StepG

namespace Brownfield
open VIRC VIRL1 VIRL2

theorem letSelT_rule {P : Assn} {τ : Ty₂} {a x y v : Atom₂} {rest : Tm₂} {Q : Atom₂ → Assn} {c : Const}
    (ha : Atom.eval a = some (.const c)) (hb : S₂.toBool c = some true) (hx : Atom.eval x = some v)
    (h : Triple P (rest.subst 0 v) Q) :
    Triple P (.letE τ (.ite a (.ret x) (.ret y)) rest) Q :=
  letE_rule (Q := fun w σ => w = v ∧ P σ)
    (ite_true_rule ha hb (ret_rule' hx (fun σ hσ => ⟨rfl, hσ⟩)))
    (fun w σ σf hw hd hwf => by obtain ⟨rfl, hP⟩ := hw; exact h σ σf hP hd hwf)

theorem letSelF_rule {P : Assn} {τ : Ty₂} {a x y v : Atom₂} {rest : Tm₂} {Q : Atom₂ → Assn} {c : Const}
    (ha : Atom.eval a = some (.const c)) (hb : S₂.toBool c = some false) (hy : Atom.eval y = some v)
    (h : Triple P (rest.subst 0 v) Q) :
    Triple P (.letE τ (.ite a (.ret x) (.ret y)) rest) Q :=
  letE_rule (Q := fun w σ => w = v ∧ P σ)
    (ite_false_rule ha hb (ret_rule' hy (fun σ hσ => ⟨rfl, hσ⟩)))
    (fun w σ σf hw hd hwf => by obtain ⟨rfl, hP⟩ := hw; exact h σ σf hP hd hwf)

syntax "vstepVWS " ident : tactic
macro_rules
  | `(tactic| vstepVWS $h) => `(tactic| first
      | vstepVWF $h
      | (refine Brownfield.letSelT_rule rfl ?_ rfl ?_; (simp [S₂, Const.toBool, Const.ofL1, Cmp.ap, Width.n, BitVec.ult, BitVec.ule] <;> vomega))
      | (refine Brownfield.letSelF_rule rfl ?_ rfl ?_; (simp [S₂, Const.toBool, Const.ofL1, Cmp.ap, Width.n, BitVec.ult, BitVec.ule] <;> vomega)))

syntax "vrunVWS " ident : tactic
macro_rules
  | `(tactic| vrunVWS $h) => `(tactic| ((try vnorm $h); repeat (any_goals (vstepVWS $h; try vnorm $h))))

end Brownfield
