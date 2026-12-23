/-
  STATUS-vir row 792 S3a (PREDICTIONS-CARES-WHOLE-S3A): T's `--gep-chain` probe, stepped. Generic; names no program.
  A pointer moved by a gep chain is probed before its first use: `letE (ite (o' = 0) (ret 0) (letE (ret cap) (load [cap, o' − 1];
  ret 0))) rest`. Its test is FALSE whenever the moved offset o' is not 0, so the probe's ELSE arm runs: an in-bounds load whose
  value is discarded. `letIteT_rule` (StepJ) steps only a TRUE test (the poison join), so a value proof stopped at every probe
  (cares_whole_s3_census.py: 12 sites in the whole's b13, b14, b46, b51).
  - `letIteF_rule`: `letIteT_rule`'s twin for a FALSE test, whose arm e₂ is proved separately to return `int 0` and keep P;
  - `vstepVWF h`/`vrunVWF h`: `vstepVW`, then `letIteF_rule` with its test closed by `simp … <;> vomega` over the context and its
    arm stepped by `vrunVW h` in a FOCUSED sub-proof, closed by `ret_rule'`.
-/
import Brownfield.S2B.StepW

namespace Brownfield
open VIRC VIRL1 VIRL2

theorem letIteF_rule {P : Assn} {τ : Ty₂} {a : Atom₂} {e₁ e₂ rest : Tm₂} {Q : Atom₂ → Assn} {c : Const}
    (ha : Atom.eval a = some (.const c)) (hb : S₂.toBool c = some false)
    (h₂ : Triple P e₂ (fun v σ => v = .const (.int 0) ∧ P σ))
    (h : Triple P (rest.subst 0 (.const (.int 0))) Q) :
    Triple P (.letE τ (.ite a e₁ e₂) rest) Q :=
  letE_rule (Q := fun v σ => v = .const (.int 0) ∧ P σ)
    (ite_false_rule ha hb h₂)
    (fun v σ σf hv hd hwf => by obtain ⟨rfl, hP⟩ := hv; exact h σ σf hP hd hwf)

syntax "vstepVWF " ident : tactic
macro_rules
  | `(tactic| vstepVWF $h) => `(tactic| first
      | vstepVW
      | (refine Brownfield.letIteF_rule rfl ?_ ?_ ?_; (simp [S₂, Const.toBool, Const.ofL1] <;> vomega);
          focus ((vrunVW $h); exact ret_rule' rfl (fun _ hσ => ⟨rfl, hσ⟩))))

syntax "vrunVWF " ident : tactic
macro_rules
  | `(tactic| vrunVWF $h) => `(tactic| ((try vnorm $h); repeat (any_goals (vstepVWF $h; try vnorm $h))))

end Brownfield
