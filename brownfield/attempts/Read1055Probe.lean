/-
  row 1055: the non-author read of rows 1051 and 1052, the three questions that Lean can answer. Written before its build. Nothing imports this file.
  1. PRICE-CJSON ADDENDUM 5 says that stage 3 needs the cells, since a cycle of 17 blocks moves no index. `SrcInRange` says that the head of every REACHABLE state is in range. It does not say that the run stops.
     So a proof of it can go by induction on the number of steps, and a cycle on which nothing moves is no obstacle to that. Here: the rule for a family of states (`srcR_family`), and a term that goes round for ever,
     moves nothing, and is in range (`loop_inRange`, `loop_never_returns`).
     PREDICTED: both are proved, on the three standard axioms at most.
  2. `#faultise_rules` prints the rules that have a twin. Which of `totalise`'s does it leave out? PREDICTED, six: ret_rule', letE_rule, letE_val, letSelT_rule, letSelF_rule, letIteF_rule.
  3. "38 only put those together, and never say what the statement at a block is" (ADDENDUM 5): which of the 38 use a rule of `Triple` in their own proofs? PREDICTED: TC_congr (pre_conseq), and none beside it but through
     `cj_total` (cj_runs, which is about runs).
-/
import Brownfield.GreenCjF
import Brownfield.S2B.SrcRS

namespace Brownfield.R1055
open VIRC VIRL1 VIRL2 Brownfield Brownfield.SR

/-! ## 1. In range, by the number of steps -/

/-- S is reached from c in at most n steps. -/
inductive Reach : Nat → Config → Config → Prop
  | refl (n : Nat) (c : Config) : Reach n c c
  | step {n : Nat} {c c' c'' : Config} : Step₂ c c' → Reach n c' c'' → Reach (n + 1) c c''

/-- Every state reached in fewer than k steps has its head in range. At k = 0 this asks for nothing. -/
def RN (k : Nat) (c : Config) : Prop := ∀ i, i < k → ∀ S, Reach i c S → Tm.HeadInR S.1

theorem reach_of_steps {c S : Config} (h : Steps₂ c S) : ∃ n, Reach n c S := by
  induction h with
  | refl c => exact ⟨0, .refl 0 c⟩
  | step h1 _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, .step h1 hn⟩

theorem srcR_of_all {c : Config} (h : ∀ k, RN k c) : SrcInRange c := by
  intro S hS
  obtain ⟨n, hn⟩ := reach_of_steps hS
  exact h (n + 1) n (Nat.lt_succ_self n) S hn

/-- `srcR_det` with the count: one step buys one. -/
theorem rn_det {k : Nat} {e e' : Tm₂} {σ : Store} (hh : Tm.HeadInR e) (hdet : ∀ c, Step₂ (e, σ) c → c = (e', σ)) (h : RN k (e', σ)) : RN (k + 1) (e, σ) := by
  intro i hi S hS
  cases hS with
  | refl => exact hh
  | step h1 h2 =>
    rw [hdet _ h1] at h2
    exact h _ (by omega) S h2

/-- The headers' statements all at once: if each follows, one step later, from all of them, then all hold. There is no measure in it, and no order of the blocks. -/
theorem srcR_family {ι : Type} (c : ι → Config) (H : ∀ k, (∀ i, RN k (c i)) → ∀ i, RN (k + 1) (c i)) : ∀ i, SrcInRange (c i) := by
  have h : ∀ k i, RN k (c i) := by
    intro k
    induction k with
    | zero => exact fun _ i hi => absurd hi (Nat.not_lt_zero i)
    | succ k ih => exact H k ih
  exact fun i => srcR_of_all fun k => h k i

/-- `f x = f x`: a cycle on which nothing moves. -/
def loopF : Atom₂ := .fix tunit tunit (.app (.var 1) (.var 0))
def loopT : Tm₂ := .app loopF (.const (.int 0))

theorem loop_step : Step loopT loopT := by
  have h := Step.appFix (a₁ := loopF) (a₂ := (.const (.int 0) : Atom₂)) (τ₁ := tunit) (τ₂ := tunit) (e := (.app (.var 1) (.var 0) : Tm₂)) (v := (.const (.int 0) : Atom₂)) rfl rfl
  exact h

theorem loop_inRange (σ : Store) : SrcInRange (loopT, σ) :=
  srcR_family (fun _ : Unit => (loopT, σ)) (fun _ ih _ => rn_det (appInR trivial) (det_app loop_step σ) (ih ())) ()

theorem loop_never_returns (σ : Store) : ¬ ∃ a σ', Steps₂ (loopT, σ) (.ret a, σ') := by
  have h : ∀ c S, Steps₂ c S → c = (loopT, σ) → S = (loopT, σ) := by
    intro c S hs
    induction hs with
    | refl => exact id
    | step h1 _ ih =>
      intro hc
      subst hc
      exact ih (det_app loop_step σ _ h1)
  rintro ⟨a, σ', hs⟩
  cases h _ _ hs rfl

/-! ## 2 and 3. Read from the environment -/

open Lean Elab Command

elab "#read1055_rules" : command => do
  let env ← getEnv
  let (r, _) := TotalOf.ruleMap env
  let f := FaultOf.rules env
  logInfo m!"RULES of totalise {r.toList.length}, of faultise {f.toList.length}; without a fault twin: {(r.toList.map (·.1)).filter (!f.contains ·)}"

elab "#read1055_uses " ids:ident+ : command => do
  let env ← getEnv
  let (r, _) := TotalOf.ruleMap env
  let mut n : Nat := 0
  for id in ids do
    let c := `Brownfield.CJV ++ id.getId
    let some ci := env.find? c | throwError "no {c}"
    n := n + 1
    let us := (((TotalOf.valueOf ci).map (·.getUsedConstants)).getD #[]).filter fun u => r.contains u || u == TotalOf.total
    if us.size > 0 then logInfo m!"USES {c}: {us.toList}"
  logInfo m!"READ {n} declarations"

#read1055_rules

#read1055_uses Hdr claim_of_top top_nil At hdr_of_at TC_congr line_step line_nl line_nil block_step block_star block_end keep str_end str_step str_esc whiteB inkB lineB blockB quoteB plainB top_end top_white
  top_line top_block top_quote top_plain at_none All at_top at_line at_block at_str all cj_claim cj_runs cj_D3

-- the control: two block proofs, which must show their rules
#read1055_uses c3 door3

end Brownfield.R1055

#print axioms Brownfield.R1055.srcR_family
#print axioms Brownfield.R1055.loop_inRange
#print axioms Brownfield.R1055.loop_never_returns
