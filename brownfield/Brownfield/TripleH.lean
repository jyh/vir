/-
  STATUS-vir row 862 H1, the PROBE (PRICE-MUSL-ITEM5 (b), PREDICTIONS-TRIPLEH-PROBE): a TOTAL twin of `Triple`. `Triple` is
  fault-freedom plus PARTIAL correctness, so it holds vacuously on a run that never stops (v1.1.1 at D3, DivergeDnExpand).
  `TripleH P e Q` adds: from every σ ⊨ P with any disjoint frame (the whole store well-formed), the ⟶₂ run REACHES a `ret`.
  ⟶₂ is deterministic, so "some run reaches a ret" is "the run halts".
  Each rule twin is the plain rule for the `Triple` half, and a forward run for the halting half, built from a step the rule's
  own premises already carry (`hstep`; the op triple's `opStep` equation; the first triple's post, which evaluates the `ret`).
  GENERIC: no program is named in this file. The names carry an `H` so a regenerated proof never resolves to a plain rule.
-/
import Brownfield.Stepper
import VIRL2.Adequacy2

namespace Brownfield.TH
open VIRC VIRL1 VIRL2 Brownfield

/-- `{P} e {v. Q}`, TOTAL: the partial triple, and every start from P (any disjoint frame) reaches a `ret`. -/
def TripleH (P : Assn) (e : Tm₂) (Q : Atom₂ → Assn) : Prop :=
  Triple P e Q ∧
    ∀ σ σf, P σ → Store.Disj σ σf → Store.WF (σ ⊎ σf) → ∃ a σ', Steps₂ (e, σ ⊎ σf) (.ret a, σ')

/-- The halting clause excludes Diverge.lean's hang form (every reached configuration has a step). -/
theorem halts_not_diverges {P : Assn} {e : Tm₂} {Q : Atom₂ → Assn} (h : TripleH P e Q) {σ σf : Store}
    (hP : P σ) (hd : Store.Disj σ σf) (hwf : Store.WF (σ ⊎ σf)) :
    ¬ ∀ S, Steps₂ (e, σ ⊎ σf) S → ∃ S', Step₂ S S' := by
  intro hall
  obtain ⟨a, σ', hs⟩ := h.2 σ σf hP hd hwf
  obtain ⟨S', hS'⟩ := hall _ hs
  exact step₂_ret_none hS'

theorem pre_conseqH {P P' : Assn} {e : Tm₂} {Q : Atom₂ → Assn} (hP : ∀ σ, P' σ → P σ) (h : TripleH P e Q) :
    TripleH P' e Q :=
  ⟨pre_conseq hP h.1, fun σ σf hp hd hwf => h.2 σ σf (hP σ hp) hd hwf⟩

theorem pre_pureH {φ : Prop} {P : Assn} {e : Tm₂} {Q : Atom₂ → Assn} (h : φ → TripleH P e Q) :
    TripleH (fun σ => φ ∧ P σ) e Q := by
  refine ⟨pre_pure (fun hφ => (h hφ).1), ?_⟩
  rintro σ σf ⟨hφ, hP⟩ hd hwf
  exact (h hφ).2 σ σf hP hd hwf

/-- The `let x:τ = e₁ in e₂` rule, total: e₁ halts at `ret a`, its post evaluates a to v, and e₂[v] halts from there. -/
theorem letE_ruleH {P : Assn} {τ : Ty₂} {e₁ e₂ : Tm₂} {Q R : Atom₂ → Assn} (h₁ : TripleH P e₁ Q)
    (h₂ : ∀ v, TripleH (Q v) (e₂.subst 0 v) R) : TripleH P (.letE τ e₁ e₂) R := by
  obtain ⟨h₁t, h₁h⟩ := h₁
  refine ⟨letE_rule h₁t (fun v => (h₂ v).1), fun σ σf hP hd hwf => ?_⟩
  obtain ⟨a, σ', hs⟩ := h₁h σ σf hP hd hwf
  obtain ⟨v, σq, hv, hdq, rfl, hwq, hQ⟩ := (h₁t σ σf hP hd hwf).2 a σ' hs
  obtain ⟨b, σ'', hs₂⟩ := (h₂ v).2 σq σf hQ hdq hwq
  exact ⟨b, σ'', (Steps₂.letE hs).trans (.step (.pure (.letRet hv)) hs₂)⟩

/-- A deterministic PURE head step, total: the step is `hstep`, then e′ halts. -/
theorem pure_step_ruleH {P : Assn} {e e' : Tm₂} {Q : Atom₂ → Assn} (hstep : Step e e')
    (hdet : ∀ σ c, Step₂ (e, σ) c → c = (e', σ)) (h : TripleH P e' Q) : TripleH P e Q := by
  refine ⟨pure_step_rule hstep hdet h.1, fun σ σf hP hd hwf => ?_⟩
  obtain ⟨a, σ', hs⟩ := h.2 σ σf hP hd hwf
  exact ⟨a, σ', .step (.pure hstep) hs⟩

/-- The `let x:τ ← o(a⃗) in e` rule, total: the op triple's `opStep` equation is the step, then e[v] halts. -/
theorem letOp_ruleH {P : Assn} {o : Op} {as : List Atom₂} {τ : Ty₂} {e : Tm₂} {R : Atom₂ → Assn} {vs : List Atom₂}
    {Q : Atom₂ → Assn} (hvs : Atom.evalL as = some vs) (ho : OpTriple P o vs Q)
    (hk : ∀ v, TripleH (Q v) (e.subst 0 v) R) : TripleH P (.letOp o as τ e) R := by
  refine ⟨letOp_rule hvs ho (fun v => (hk v).1), fun σ σf hP hd hwf => ?_⟩
  obtain ⟨v, σq, hop, hdq, hwfq, hQ⟩ := ho σ σf hP hd hwf
  obtain ⟨a, σ', hs⟩ := (hk v).2 σq σf hQ hdq hwfq
  exact ⟨a, σ', .step (.op hvs hop) hs⟩

/-- Green.lean's `ldR`, total: its proof text with each rule replaced by its twin. -/
theorem ldRH {pb : Int} {n : Nat} {g : Int → Int} {A : Assn} {as : List Atom₂} {τ : Ty₂} {e : Tm₂} {Q : Atom₂ → Assn}
    {j : Int} (hvs : Atom.evalL as = some [.const (.cap pb), .const (.int j)]) (hj : 0 ≤ j ∧ j < n)
    (hk : TripleH (A ∗ RegionAt pb n g) (e.subst 0 (.const (.int (g (pb + j))))) Q) :
    TripleH (A ∗ RegionAt pb n g) (.letOp .load as τ e) Q :=
  pre_conseqH (fun _ h => sep_comm h) <|
    letOp_ruleH hvs (op_frame A (load_at pb n g j hj))
      (fun _ => pre_conseqH (fun _ h => sep_pure_left h)
        (pre_pureH (fun hv => by subst hv; exact pre_conseqH (fun _ h => sep_comm h) hk)))

/-- Stepper.lean's `ld1`, total: `pre_conseq` over `ldR`, both twinned. -/
theorem ld1H {p : Int} {n : Nat} {f : Int → Int} {as : List Atom₂} {τ : Ty₂} {e : Tm₂} {Q : Atom₂ → Assn} {j : Int}
    (hvs : Atom.evalL as = some [.const (.cap p), .const (.int j)]) (hj : 0 ≤ j ∧ j < n)
    (hk : TripleH (RegionAt p n f) (e.subst 0 (.const (.int (f (p + j))))) Q) :
    TripleH (RegionAt p n f) (.letOp .load as τ e) Q :=
  pre_conseqH (fun _ h => emp_sep h) (ldRH hvs hj (pre_conseqH (fun _ h => sep_emp_inv h) hk))

end Brownfield.TH

#print axioms Brownfield.TH.halts_not_diverges
#print axioms Brownfield.TH.letE_ruleH
#print axioms Brownfield.TH.pure_step_ruleH
#print axioms Brownfield.TH.ld1H
