/-
  STATUS-vir row 823 S1 (PREDICTIONS-UNESC-W-S1): the rules T's `--in-tag` DISPATCH needs on a right-nested four-region
  precondition. Generic; names no program.
  A read through a tagged pointer is `let y = (if t = 1 then (let q = ret cap₁ in let z ← load [q, o] in ret z) else …) in rest`.
  StepW steps none of it: its `ite` rules are for a TOP-LEVEL `ite`, `letRet_rule` for a `let` of a `ret`, and its loads reach
  the first two regions only.
  - `letIte_true_rule`/`letIte_false_rule`: `let y = (if a then e₁ else e₂) in rest` takes the branch `a` decides (a PURE step,
    by `pure_step_rule`);
  - `letLetRet_rule`: `let y = (let q = ret a in e) in rest` substitutes q (a PURE step);
  - `ld3`/`ld4`: a load on the THIRD or the LAST region of four (StepW's `st3`/`st4` for loads);
  - `letE_val`: a `let` whose bound computation returns a KNOWN value v and keeps the precondition;
  - `dispLd3`/`dispLd4`: `let y = (let z ← load [cap p, j] in ret z) in rest` on region 3 or 4 is `rest` at `f (p + j)`; the value
    is the region's cell, so nothing is left for `refine` to guess (card refine-unassigned-implicit);
  - `vstepVW4`/`vrunVW4`: `vstepVW`, then those five stepping rules. Only shapes a smoke lemma exercises are included (no direct
    load from region 3 or 4: the W twins read s1 and s2 only through the dispatch).
-/
import Brownfield.S2B.StepW

namespace Brownfield
open VIRC VIRL1 VIRL2

theorem det_letIte {τ : Ty₂} {a : Atom₂} {e₁ e₂ rest e' : Tm₂} (hs : Step (.letE τ (.ite a e₁ e₂) rest) e') :
    ∀ σ c, Step₂ (.letE τ (.ite a e₁ e₂) rest, σ) c → c = (e', σ) := by
  intro σ c h
  cases h with
  | pure h' => rw [← determinism hs h']
  | letStep h' =>
    cases h' with
    | pure h'' => rw [← determinism hs (.letStep h'')]

theorem letIte_true_rule {P : Assn} {τ : Ty₂} {a : Atom₂} {e₁ e₂ rest : Tm₂} {Q : Atom₂ → Assn} {c : Const}
    (ha : Atom.eval a = some (.const c)) (hb : S₂.toBool c = some true) (h : Triple P (.letE τ e₁ rest) Q) :
    Triple P (.letE τ (.ite a e₁ e₂) rest) Q :=
  pure_step_rule (.letStep (.iteT ha hb)) (det_letIte (.letStep (.iteT ha hb))) h

theorem letIte_false_rule {P : Assn} {τ : Ty₂} {a : Atom₂} {e₁ e₂ rest : Tm₂} {Q : Atom₂ → Assn} {c : Const}
    (ha : Atom.eval a = some (.const c)) (hb : S₂.toBool c = some false) (h : Triple P (.letE τ e₂ rest) Q) :
    Triple P (.letE τ (.ite a e₁ e₂) rest) Q :=
  pure_step_rule (.letStep (.iteF ha hb)) (det_letIte (.letStep (.iteF ha hb))) h

theorem det_letLetRet {τ τ₁ : Ty₂} {a : Atom₂} {e rest e' : Tm₂} (hs : Step (.letE τ (.letE τ₁ (.ret a) e) rest) e') :
    ∀ σ c, Step₂ (.letE τ (.letE τ₁ (.ret a) e) rest, σ) c → c = (e', σ) := by
  intro σ c h
  cases h with
  | pure h' => rw [← determinism hs h']
  | letStep h' =>
    cases h' with
    | pure h'' => rw [← determinism hs (.letStep h'')]
    | letStep h'' => exact (step₂_ret_none h'').elim

theorem letLetRet_rule {P : Assn} {τ τ₁ : Ty₂} {a v : Atom₂} {e rest : Tm₂} {Q : Atom₂ → Assn}
    (ha : Atom.eval a = some v) (h : Triple P (.letE τ (e.subst 0 v) rest) Q) :
    Triple P (.letE τ (.letE τ₁ (.ret a) e) rest) Q :=
  pure_step_rule (.letStep (.letRet ha)) (det_letLetRet (.letStep (.letRet ha))) h

theorem ld3 {A B R : Assn} {p : Int} {n : Nat} {f : Int → Int} {as : List Atom₂} {τ : Ty₂} {e : Tm₂}
    {Q : Atom₂ → Assn} {j : Int} (hvs : Atom.evalL as = some [.const (.cap p), .const (.int j)]) (hj : 0 ≤ j ∧ j < n)
    (hk : Triple (A ∗ (B ∗ (RegionAt p n f ∗ R))) (e.subst 0 (.const (.int (f (p + j))))) Q) :
    Triple (A ∗ (B ∗ (RegionAt p n f ∗ R))) (.letOp .load as τ e) Q :=
  ldF (F := A ∗ (B ∗ R))
    (fun _ h => sep_swap (sep_mono (fun _ h => h) (fun _ h => sep_swap h) h))
    (fun _ h => sep_mono (fun _ h => h) (fun _ h => sep_swap h) (sep_swap h)) hvs hj hk

theorem ld4 {A B C : Assn} {p : Int} {n : Nat} {f : Int → Int} {as : List Atom₂} {τ : Ty₂} {e : Tm₂}
    {Q : Atom₂ → Assn} {j : Int} (hvs : Atom.evalL as = some [.const (.cap p), .const (.int j)]) (hj : 0 ≤ j ∧ j < n)
    (hk : Triple (A ∗ (B ∗ (C ∗ RegionAt p n f))) (e.subst 0 (.const (.int (f (p + j))))) Q) :
    Triple (A ∗ (B ∗ (C ∗ RegionAt p n f))) (.letOp .load as τ e) Q :=
  pre_conseq (fun _ h => sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h) (fun _ h => sep_comm h) h) h)
    (ld3 hvs hj (pre_conseq
      (fun _ h => sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h) (fun _ h => sep_comm h) h) h) hk))

theorem letE_val {P : Assn} {τ : Ty₂} {e₁ rest : Tm₂} {Q : Atom₂ → Assn} (v : Atom₂)
    (h₁ : Triple P e₁ (fun w σ => w = v ∧ P σ)) (h₂ : Triple P (rest.subst 0 v) Q) : Triple P (.letE τ e₁ rest) Q :=
  letE_rule h₁ (fun w σ σf hv hd hwf => by obtain ⟨rfl, hP⟩ := hv; exact h₂ σ σf hP hd hwf)

theorem dispLd3 {A B R : Assn} {p : Int} {n : Nat} {f : Int → Int} {as : List Atom₂} {τ τ₂ : Ty₂} {rest : Tm₂}
    {Q : Atom₂ → Assn} {j : Int} (hvs : Atom.evalL as = some [.const (.cap p), .const (.int j)]) (hj : 0 ≤ j ∧ j < n)
    (hk : Triple (A ∗ (B ∗ (RegionAt p n f ∗ R))) (rest.subst 0 (.const (.int (f (p + j))))) Q) :
    Triple (A ∗ (B ∗ (RegionAt p n f ∗ R))) (.letE τ (.letOp .load as τ₂ (.ret (.var 0))) rest) Q :=
  letE_val (.const (.int (f (p + j)))) (ld3 hvs hj (ret_rule' rfl (fun _ h => ⟨rfl, h⟩))) hk

theorem dispLd4 {A B C : Assn} {p : Int} {n : Nat} {f : Int → Int} {as : List Atom₂} {τ τ₂ : Ty₂} {rest : Tm₂}
    {Q : Atom₂ → Assn} {j : Int} (hvs : Atom.evalL as = some [.const (.cap p), .const (.int j)]) (hj : 0 ≤ j ∧ j < n)
    (hk : Triple (A ∗ (B ∗ (C ∗ RegionAt p n f))) (rest.subst 0 (.const (.int (f (p + j))))) Q) :
    Triple (A ∗ (B ∗ (C ∗ RegionAt p n f))) (.letE τ (.letOp .load as τ₂ (.ret (.var 0))) rest) Q :=
  letE_val (.const (.int (f (p + j)))) (ld4 hvs hj (ret_rule' rfl (fun _ h => ⟨rfl, h⟩))) hk

macro "vstepVW4" : tactic => `(tactic| first
  | vstepVW
  | (refine Brownfield.letIte_true_rule rfl ?_ ?_;
      (simp [S₂, Const.toBool, Const.ofL1, Cmp.ap, Width.n, BitVec.ult, BitVec.ule] <;> vomega))
  | (refine Brownfield.letIte_false_rule rfl ?_ ?_;
      (simp [S₂, Const.toBool, Const.ofL1, Cmp.ap, Width.n, BitVec.ult, BitVec.ule] <;> vomega))
  | refine Brownfield.letLetRet_rule rfl ?_
  | (refine Brownfield.dispLd3 rfl ⟨?_, ?_⟩ ?_; omega; omega)
  | (refine Brownfield.dispLd4 rfl ⟨?_, ?_⟩ ?_; omega; omega))

syntax "vrunVW4 " ident : tactic
macro_rules
  | `(tactic| vrunVW4 $h) => `(tactic| ((try vnorm $h); repeat (any_goals (vstepVW4; try vnorm $h))))

end Brownfield
