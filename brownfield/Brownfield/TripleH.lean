/-
  STATUS-vir row 862 H1, the PROBE (PRICE-MUSL-ITEM5 (b), PREDICTIONS-TRIPLEH-PROBE): a TOTAL twin of `Triple`. `Triple` is
  fault-freedom plus PARTIAL correctness, so it holds vacuously on a run that never stops (v1.1.1 at D3, DivergeDnExpand).
  `TripleH P e Q` adds: from every σ ⊨ P with any disjoint frame (the whole store well-formed), the ⟶₂ run REACHES a `ret`.
  ⟶₂ is deterministic, so "some run reaches a ret" is "the run halts".
  Each rule twin is the plain rule for the `Triple` half, and a forward run for the halting half, built from a step the rule's
  own premises already carry (`hstep`; the op triple's `opStep` equation; the first triple's post, which evaluates the `ret`).
  GENERIC: no program is named in this file. The names carry an `H` so a regenerated proof never resolves to a plain rule.
  Row 862 H1 WHOLE (PREDICTIONS-TRIPLEH-H1): the rules DnClaim's proof reaches. Three are hand-written (`ret_rule'H`, halted
  by `Steps₂.refl`; `step_backH`, the one BACKWARD rule, with a determinism premise; `letIteT_ruleH`, whose plain proof unfolds
  `Triple`). The rest, and the macros `vstepVH`/`vstepVJH`/`vrunVJH`, are TRANSCRIBED by tools/mk_tripleh_twins.py into the
  marked regions (never edit them by hand; `--check` says whether they are a fresh generation). `witness_vrunVJH` drives the
  macro twin on a closed term, the macro's non-vacuity check (a macro is not elaborated until it is used).
-/
import Brownfield.S2B.StepW4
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

/-- Triples.lean's `ret_rule'`, total: a `ret` has already halted (`Steps₂.refl`). -/
theorem ret_rule'H {P : Assn} {a v : Atom₂} {Q : Atom₂ → Assn} (hv : a.eval = some v) (hP : ∀ σ, P σ → Q v σ) :
    TripleH P (.ret a) Q :=
  ⟨ret_rule' hv hP, fun σ σf _ _ _ => ⟨a, σ ⊎ σf, .refl _⟩⟩

/-- Stepper.lean's `step_back`, total. The one BACKWARD rule: the halting run from e must pass through e′, so the twin takes
  the determinism premise `pure_step_rule` already takes; the plain rule needs none. A run of length 0 would make e a `ret`. -/
theorem step_backH {P : Assn} {e e' : Tm₂} {Q : Atom₂ → Assn} (hstep : Step e e')
    (hdet : ∀ σ c, Step₂ (e, σ) c → c = (e', σ)) (h : TripleH P e Q) : TripleH P e' Q := by
  refine ⟨step_back hstep h.1, fun σ σf hP hd hwf => ?_⟩
  obtain ⟨a, σ', hs⟩ := h.2 σ σf hP hd hwf
  cases hs with
  | refl => exact (step₂_ret_none (Step₂.pure (σ := σ ⊎ σf) hstep)).elim
  | step h1 hrest =>
    obtain rfl := hdet _ _ h1
    exact ⟨a, σ', hrest⟩

-- BEGIN mk_tripleh_twins rules
/-- Twin of `Brownfield.letRet_rule` (Brownfield/Green.lean:40), by rename (tools/mk_tripleh_twins.py). -/
theorem letRet_ruleH {P : Assn} {τ : Ty₂} {a v : Atom₂} {e₂ : Tm₂} {Q : Atom₂ → Assn}
    (ha : Atom.eval a = some v) (h : TripleH P (e₂.subst 0 v) Q) : TripleH P (.letE τ (.ret a) e₂) Q :=
  pure_step_ruleH (.letRet ha) (det_letRet (.letRet ha)) h

/-- Twin of `Brownfield.ite_true_rule` (Brownfield/Green.lean:32), by rename (tools/mk_tripleh_twins.py). -/
theorem ite_true_ruleH {P : Assn} {a : Atom₂} {e₁ e₂ : Tm₂} {Q : Atom₂ → Assn} {c : Const}
    (ha : Atom.eval a = some (.const c)) (hb : S₂.toBool c = some true) (h : TripleH P e₁ Q) : TripleH P (.ite a e₁ e₂) Q :=
  pure_step_ruleH (.iteT ha hb) (det_ite (.iteT ha hb)) h

/-- Twin of `Brownfield.ite_false_rule` (Brownfield/Green.lean:36), by rename (tools/mk_tripleh_twins.py). -/
theorem ite_false_ruleH {P : Assn} {a : Atom₂} {e₁ e₂ : Tm₂} {Q : Atom₂ → Assn} {c : Const}
    (ha : Atom.eval a = some (.const c)) (hb : S₂.toBool c = some false) (h : TripleH P e₂ Q) : TripleH P (.ite a e₁ e₂) Q :=
  pure_step_ruleH (.iteF ha hb) (det_ite (.iteF ha hb)) h

/-- Twin of `Brownfield.ldL` (Brownfield/Green.lean:63), by rename (tools/mk_tripleh_twins.py). -/
theorem ldLH {p : Int} {n : Nat} {f : Int → Int} {R : Assn} {as : List Atom₂} {τ : Ty₂} {e : Tm₂} {Q : Atom₂ → Assn} {j : Int}
    (hvs : Atom.evalL as = some [.const (.cap p), .const (.int j)]) (hj : 0 ≤ j ∧ j < n)
    (hk : TripleH (RegionAt p n f ∗ R) (e.subst 0 (.const (.int (f (p + j))))) Q) :
    TripleH (RegionAt p n f ∗ R) (.letOp .load as τ e) Q :=
  letOp_ruleH hvs (op_frame R (load_at p n f j hj))
    (fun _ => pre_conseqH (fun _ h => sep_pure_left h) (pre_pureH (fun hv => by subst hv; exact hk)))

/-- Twin of `Brownfield.stR` (Brownfield/Green.lean:79), by rename (tools/mk_tripleh_twins.py). -/
theorem stRH {pb : Int} {n : Nat} {g : Int → Int} {A : Assn} {as : List Atom₂} {τ : Ty₂} {e : Tm₂} {Q : Atom₂ → Assn}
    {j w : Int} (hvs : Atom.evalL as = some [.const (.cap pb), .const (.int j), .const (.int w)]) (hj : 0 ≤ j ∧ j < n)
    (hk : TripleH (A ∗ RegionAt pb n (Function.update g (pb + j) w)) (e.subst 0 (.const (.cap pb))) Q) :
    TripleH (A ∗ RegionAt pb n g) (.letOp .store as τ e) Q :=
  pre_conseqH (fun _ h => sep_comm h) <|
    letOp_ruleH hvs (op_frame A (store_at pb n g j w hj))
      (fun _ => pre_conseqH (fun _ h => sep_pure_left h)
        (pre_pureH (fun hc => by subst hc; exact pre_conseqH (fun _ h => sep_comm h) hk)))

/-- Twin of `Brownfield.freeR` (Brownfield/Green.lean:88), by rename (tools/mk_tripleh_twins.py). -/
theorem freeRH {pb : Int} {n : Nat} {g : Int → Int} {A : Assn} {as : List Atom₂} {τ : Ty₂} {e : Tm₂} {Q : Atom₂ → Assn}
    (hvs : Atom.evalL as = some [.const (.cap pb)]) (hk : TripleH A (e.subst 0 (.const .unit)) Q) :
    TripleH (A ∗ RegionAt pb n g) (.letOp .free as τ e) Q :=
  pre_conseqH (fun _ h => sep_comm h) <|
    letOp_ruleH hvs (op_frame A (free_at pb n g))
      (fun _ => pre_conseqH (fun _ h => ⟨(sep_pure_left h).1, sep_emp_inv (sep_pure_left h).2⟩)
        (pre_pureH (fun hv => by subst hv; exact hk)))

/-- Twin of `Brownfield.mopR` (Brownfield/TLGreen.lean:25), by rename (tools/mk_tripleh_twins.py). -/
theorem mopRH {P : Assn} {q : MOp} {as : List Atom₂} {τ : Ty₂} {e : Tm₂} {Q : Atom₂ → Assn} {vs : List Atom₂} {c : Const}
    (hvs : Atom.evalL as = some vs) (hq : (VIRL1.constsOf vs).bind q.apply = some c)
    (hk : TripleH P (e.subst 0 (.const c)) Q) : TripleH P (.letOp (.m q) as τ e) Q :=
  letOp_ruleH hvs (mop_at q vs c hq) (fun _ => pre_pureH (fun hv => by subst hv; exact hk))

/-- Twin of `Brownfield.ite_both` (Brownfield/Stepper.lean:117), by rename (tools/mk_tripleh_twins.py). -/
theorem ite_bothH {P : Assn} {a : Atom₂} {e₁ e₂ : Tm₂} {Q : Atom₂ → Assn} {c : Const} {β : Bool}
    (ha : Atom.eval a = some (.const c)) (hb : S₂.toBool c = some β) (h₁ : TripleH P e₁ Q) (h₂ : TripleH P e₂ Q) :
    TripleH P (.ite a e₁ e₂) Q := by
  cases β with
  | true => exact ite_true_ruleH ha hb h₁
  | false => exact ite_false_ruleH ha hb h₂

/-- Twin of `Brownfield.ite_cases` (Brownfield/StepperV.lean:14), by rename (tools/mk_tripleh_twins.py). -/
theorem ite_casesH {P : Assn} {a : Atom₂} {e₁ e₂ : Tm₂} {Q : Atom₂ → Assn} {c : Const} {β : Bool}
    (ha : Atom.eval a = some (.const c)) (hb : S₂.toBool c = some β) (h₁ : β = true → TripleH P e₁ Q)
    (h₂ : β = false → TripleH P e₂ Q) : TripleH P (.ite a e₁ e₂) Q := by
  cases β with
  | true => exact ite_true_ruleH ha hb (h₁ rfl)
  | false => exact ite_false_ruleH ha hb (h₂ rfl)

/-- Twin of `Brownfield.letIte_true_rule` (Brownfield/S2B/StepW4.lean:31), by rename (tools/mk_tripleh_twins.py). -/
theorem letIte_true_ruleH {P : Assn} {τ : Ty₂} {a : Atom₂} {e₁ e₂ rest : Tm₂} {Q : Atom₂ → Assn} {c : Const}
    (ha : Atom.eval a = some (.const c)) (hb : S₂.toBool c = some true) (h : TripleH P (.letE τ e₁ rest) Q) :
    TripleH P (.letE τ (.ite a e₁ e₂) rest) Q :=
  pure_step_ruleH (.letStep (.iteT ha hb)) (det_letIte (.letStep (.iteT ha hb))) h

/-- Twin of `Brownfield.letIte_false_rule` (Brownfield/S2B/StepW4.lean:36), by rename (tools/mk_tripleh_twins.py). -/
theorem letIte_false_ruleH {P : Assn} {τ : Ty₂} {a : Atom₂} {e₁ e₂ rest : Tm₂} {Q : Atom₂ → Assn} {c : Const}
    (ha : Atom.eval a = some (.const c)) (hb : S₂.toBool c = some false) (h : TripleH P (.letE τ e₂ rest) Q) :
    TripleH P (.letE τ (.ite a e₁ e₂) rest) Q :=
  pure_step_ruleH (.letStep (.iteF ha hb)) (det_letIte (.letStep (.iteF ha hb))) h

/-- Twin of `Brownfield.dispatch` (Brownfield/Stepper.lean:50), by rename (tools/mk_tripleh_twins.py). -/
theorem dispatchH {P : Assn} {Q : Atom₂ → Assn} {F v : Atom₂} {t : Nat}
    (hv : Atom.eval (.fst (Atom.subst v 0 F)) = some (.const (.int t))) :
    ∀ (bs : List Code) (k j : Nat) (d b : Code), bs[j]? = some b → t = k + j →
      TripleH P (((raiseT b).subst 0 v).subst 0 F) Q →
      TripleH P (((raiseT (chain k bs d)).subst 0 v).subst 0 F) Q := by
  intro bs
  induction bs with
  | nil => intro k j d b hb; simp at hb
  | cons b₀ bs ih =>
    intro k j d b hb ht h
    show TripleH P (.ite (.prim .eq [.fst (Atom.subst v 0 F), .const (.int k)])
      (((raiseT b₀).subst 0 v).subst 0 F) (((raiseT (chain (k + 1) bs d)).subst 0 v).subst 0 F)) Q
    cases j with
    | zero =>
      simp at hb
      subst hb
      exact ite_true_ruleH (tag_eval hv k) (by simp [S₂, Const.toBool]; omega) h
    | succ j =>
      simp at hb
      exact ite_false_ruleH (tag_eval hv k) (by simp [S₂, Const.toBool]; omega) (ih (k + 1) j d b hb (by omega) h)

/-- Twin of `Brownfield.dispatch_default` (Brownfield/Stepper.lean:72), by rename (tools/mk_tripleh_twins.py). -/
theorem dispatch_defaultH {P : Assn} {Q : Atom₂ → Assn} {F v : Atom₂} {t : Nat}
    (hv : Atom.eval (.fst (Atom.subst v 0 F)) = some (.const (.int t))) :
    ∀ (bs : List Code) (k : Nat) (d : Code), t = k + bs.length →
      TripleH P (((raiseT d).subst 0 v).subst 0 F) Q →
      TripleH P (((raiseT (chain k bs d)).subst 0 v).subst 0 F) Q := by
  intro bs
  induction bs with
  | nil => intro k d _ h; exact h
  | cons b₀ bs ih =>
    intro k d ht h
    simp only [List.length_cons] at ht
    show TripleH P (.ite (.prim .eq [.fst (Atom.subst v 0 F), .const (.int k)])
      (((raiseT b₀).subst 0 v).subst 0 F) (((raiseT (chain (k + 1) bs d)).subst 0 v).subst 0 F)) Q
    exact ite_false_ruleH (tag_eval hv k) (by simp [S₂, Const.toBool]; omega) (ih (k + 1) d (by omega) h)

/-- Twin of `Brownfield.enter` (Brownfield/Stepper.lean:88), by rename (tools/mk_tripleh_twins.py). -/
theorem enterH {P : Assn} {Q : Atom₂ → Assn} {D d : Code} {bs : List Code} {a v : Atom₂} {b : Code} (t : Nat)
    (hD : D = chain 0 bs d) (ha : Atom.eval a = some v)
    (hv : Atom.eval (.fst (Atom.subst v 0 (.fix tunit tunit (raiseT D)))) = some (.const (.int t)))
    (hb : bs[t]? = some b)
    (h : TripleH P (((raiseT b).subst 0 v).subst 0 (.fix tunit tunit (raiseT D))) Q) :
    TripleH P (.app (.fix tunit tunit (raiseT D)) a) Q := by
  have h' := dispatchH hv bs 0 t d b hb (by omega) h
  rw [← hD] at h'
  exact pure_step_ruleH (.appFix rfl ha) (det_app (.appFix rfl ha)) h'

/-- Twin of `Brownfield.enter_default` (Brownfield/Stepper.lean:99), by rename (tools/mk_tripleh_twins.py). -/
theorem enter_defaultH {P : Assn} {Q : Atom₂ → Assn} {D d : Code} {bs : List Code} {a v : Atom₂} (t : Nat)
    (hD : D = chain 0 bs d) (ha : Atom.eval a = some v)
    (hv : Atom.eval (.fst (Atom.subst v 0 (.fix tunit tunit (raiseT D)))) = some (.const (.int t)))
    (ht : t = bs.length)
    (h : TripleH P (((raiseT d).subst 0 v).subst 0 (.fix tunit tunit (raiseT D))) Q) :
    TripleH P (.app (.fix tunit tunit (raiseT D)) a) Q := by
  have h' := dispatch_defaultH hv bs 0 d (by omega) h
  rw [← hD] at h'
  exact pure_step_ruleH (.appFix rfl ha) (det_app (.appFix rfl ha)) h'

/-- Twin of `Brownfield.jump_congr` (Brownfield/Stepper.lean:35), by rename (tools/mk_tripleh_twins.py). -/
theorem jump_congrH {P : Assn} {Q : Atom₂ → Assn} {e : Tm₂} {a a' v : Atom₂}
    (h : TripleH P (.app (.fix tunit tunit e) a') Q) (ha : Atom.eval a = some v) (ha' : Atom.eval a' = some v) :
    TripleH P (.app (.fix tunit tunit e) a) Q :=
  pure_step_ruleH (.appFix rfl ha) (det_app (.appFix rfl ha)) (step_backH (.appFix rfl ha') (det_app (.appFix rfl ha')) h)
-- END mk_tripleh_twins rules

/-- StepJ.lean's `letIteT_rule`, total. Its plain continuation unfolds `Triple`; the twin's is `pre_pureH`. -/
theorem letIteT_ruleH {P : Assn} {τ : Ty₂} {a : Atom₂} {e rest : Tm₂} {Q : Atom₂ → Assn} {c : Const}
    (ha : Atom.eval a = some (.const c)) (hb : S₂.toBool c = some true)
    (h : TripleH P (rest.subst 0 (.const (.int 0))) Q) :
    TripleH P (.letE τ (.ite a (.ret (.const (.int 0))) e) rest) Q :=
  letE_ruleH (Q := fun v σ => v = .const (.int 0) ∧ P σ)
    (ite_true_ruleH ha hb (ret_rule'H rfl (fun σ hσ => ⟨rfl, hσ⟩)))
    (fun _ => pre_pureH (fun hv => by subst hv; exact h))

-- BEGIN mk_tripleh_twins macros
/-- Twin of `vstepV` (Brownfield/StepperV.lean:46), by rename: each rule its fully qualified twin. -/
macro "vstepVH" : tactic => `(tactic| first
  | refine Brownfield.TH.letRet_ruleH rfl ?_
  | refine Brownfield.TH.mopRH rfl rfl ?_
  | (refine Brownfield.TH.ite_true_ruleH rfl ?_ ?_; (simp [S₂, Const.toBool, Const.ofL1, Cmp.ap, Width.n, BitVec.ult, BitVec.ule] <;> vomega))
  | (refine Brownfield.TH.ite_false_ruleH rfl ?_ ?_; (simp [S₂, Const.toBool, Const.ofL1, Cmp.ap, Width.n, BitVec.ult, BitVec.ule] <;> vomega))
  | (refine Brownfield.TH.ld1H rfl ⟨?_, ?_⟩ ?_; omega; omega)
  | (refine Brownfield.TH.ldLH rfl ⟨?_, ?_⟩ ?_; omega; omega)
  | (refine Brownfield.TH.ldRH rfl ⟨?_, ?_⟩ ?_; omega; omega)
  | (refine Brownfield.TH.stRH rfl ⟨?_, ?_⟩ ?_; omega; omega)
  | refine Brownfield.TH.freeRH rfl ?_
  | fail "vstepVH: no in-block rule applies")

/-- Twin of `vstepVJ` (Brownfield/S2B/StepJ.lean:44), by rename: each rule its fully qualified twin. -/
macro "vstepVJH" : tactic => `(tactic| first
  | vstepVH
  | (refine Brownfield.TH.letIteT_ruleH rfl ?_ ?_; (simp [S₂, Const.toBool, Const.ofL1] <;> vomega)))

/-- Twin of `vrunVJ` (Brownfield/S2B/StepJ.lean:48), by rename: each rule its fully qualified twin. -/
syntax "vrunVJH " ident : tactic
macro_rules
  | `(tactic| vrunVJH $h) => `(tactic| ((try vnorm $h); repeat (any_goals (vstepVJH; try vnorm $h))))
-- END mk_tripleh_twins macros

/-- The witness's postcondition and its last step. -/
def witQ : Atom₂ → Assn := fun v σ => v = .const (.int 1) ∧ Assn.emp σ

theorem witness_ret : TripleH Assn.emp (.ret (.const (.int 1))) witQ :=
  ret_rule'H rfl (fun _ h => ⟨rfl, h⟩)

/-- `vrunVJH` on a closed term: `letIteT_ruleH` (vstepVJH's own alternative), then `letRet_ruleH` (vstepVH's), then a `ret`. -/
theorem witness_vrunVJH :
    TripleH Assn.emp (.letE tunit (.ite (.const (.bool true)) (.ret (.const (.int 0))) (.ret (.const (.int 5))))
      (.letE tunit (.ret (.const (.int 1))) (.ret (.var 0)))) witQ := by
  vrunVJH Nat.add_zero
  exact witness_ret

end Brownfield.TH

-- BEGIN mk_tripleh_twins axioms
#print axioms Brownfield.TH.halts_not_diverges
#print axioms Brownfield.TH.pre_conseqH
#print axioms Brownfield.TH.pre_pureH
#print axioms Brownfield.TH.letE_ruleH
#print axioms Brownfield.TH.pure_step_ruleH
#print axioms Brownfield.TH.letOp_ruleH
#print axioms Brownfield.TH.ldRH
#print axioms Brownfield.TH.ld1H
#print axioms Brownfield.TH.ret_rule'H
#print axioms Brownfield.TH.step_backH
#print axioms Brownfield.TH.letRet_ruleH
#print axioms Brownfield.TH.ite_true_ruleH
#print axioms Brownfield.TH.ite_false_ruleH
#print axioms Brownfield.TH.ldLH
#print axioms Brownfield.TH.stRH
#print axioms Brownfield.TH.freeRH
#print axioms Brownfield.TH.mopRH
#print axioms Brownfield.TH.ite_bothH
#print axioms Brownfield.TH.ite_casesH
#print axioms Brownfield.TH.letIte_true_ruleH
#print axioms Brownfield.TH.letIte_false_ruleH
#print axioms Brownfield.TH.dispatchH
#print axioms Brownfield.TH.dispatch_defaultH
#print axioms Brownfield.TH.enterH
#print axioms Brownfield.TH.enter_defaultH
#print axioms Brownfield.TH.jump_congrH
#print axioms Brownfield.TH.letIteT_ruleH
#print axioms Brownfield.TH.witness_ret
#print axioms Brownfield.TH.witness_vrunVJH
-- END mk_tripleh_twins axioms
