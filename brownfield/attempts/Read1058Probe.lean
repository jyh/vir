/-
  row 1058: the non-author read of row 1057 and of READ-1055's F1, the parts that Lean can answer. Written before its build. Nothing imports this file.
  1. READ-1055 F1 says that stage 3 can go by the number of steps, with "twins of SrcR/SrcRS's rules by rename, enterR the one that spends a step". cJSON's term has 28 of T's `--poison-join` heads, so the stepper it needs is StepJ's (`vstepRSNJ`).
     That one also names `srcR_pj`, whose proof takes the run of a `let` apart (`srcR_letE`, `steps₂_letE`), and `jumpR`, whose proof goes one step forward and one back. Those are no renames: here is every counted twin that the stepper and the jumps need.
     PREDICTED: all are proved, on the three standard axioms at most; new and not a rename are `reach_letE`, `rn_succ`, `rn_mono` and `jumpRN`.
  2. RESULTS-CJSON-DOMAIN's table says of `cj_reads_behind`: "and that state is a load of the first cell behind the buffer", that is, the state that `cj_faults` speaks of. The two theorems each give a state. That it is one state needs the run to be
     deterministic: `every_fault_behind`. PREDICTED: proved from `cj_run` and `stuck_unique`.
-/
import Brownfield.GreenCjF
import Brownfield.S2B.StepJ

namespace Brownfield.R1058
open VIRC VIRL1 VIRL2 Brownfield Brownfield.SR Brownfield.SRS

/-! ## 0. Read1055Probe's definitions, again (nothing imports that file) -/

inductive Reach : Nat → Config → Config → Prop
  | refl (n : Nat) (c : Config) : Reach n c c
  | step {n : Nat} {c c' c'' : Config} : Step₂ c c' → Reach n c' c'' → Reach (n + 1) c c''

/-- Every state reached in fewer than k steps has its head in range. -/
def RN (k : Nat) (c : Config) : Prop := ∀ i, i < k → ∀ S, Reach i c S → Tm.HeadInR S.1

/-! ## 1. The rules that are no rename -/

theorem rn_mono {j k : Nat} {c : Config} (h : RN k c) (hjk : j ≤ k) : RN j c := fun i hi => h i (Nat.lt_of_lt_of_le hi hjk)

theorem rn_succ {k : Nat} {c c' : Config} (h : RN (k + 1) c) (hs : Step₂ c c') : RN k c' :=
  fun i hi S hS => h (i + 1) (Nat.succ_lt_succ hi) S (.step hs hS)

/-- One deterministic step buys one. -/
theorem rn_det1 {k : Nat} {e e' : Tm₂} {σ : Store} (hh : Tm.HeadInR e) (hdet : ∀ c, Step₂ (e, σ) c → c = (e', σ)) (h : RN k (e', σ)) : RN (k + 1) (e, σ) := by
  intro i hi S hS
  cases hS with
  | refl => exact hh
  | step h1 h2 =>
    rw [hdet _ h1] at h2
    exact h _ (by omega) S h2

/-- `srcR_det`'s twin. -/
theorem rn_det {k : Nat} {e e' : Tm₂} {σ : Store} (hh : Tm.HeadInR e) (hdet : ∀ c, Step₂ (e, σ) c → c = (e', σ)) (h : RN k (e', σ)) : RN k (e, σ) :=
  rn_mono (rn_det1 hh hdet h) (Nat.le_succ k)

theorem reach_steps {n : Nat} {c S : Config} (h : Reach n c S) : Steps₂ c S := by
  induction h with
  | refl => exact .refl _
  | step h1 _ ih => exact .step h1 ih

/-- `steps₂_letE` with the count: the steps of the head and those of the rest are not more than those of the whole. -/
theorem reach_letE {n : Nat} {τ : Ty₂} {e₁ e₂ : Tm₂} {σ : Store} {c : Config} (h : Reach n (Tm.letE τ e₁ e₂, σ) c) :
    (∃ e₁' σ', Reach n (e₁, σ) (e₁', σ') ∧ c = (Tm.letE τ e₁' e₂, σ')) ∨
    (∃ a v σ', Steps₂ (e₁, σ) (.ret a, σ') ∧ Atom.eval a = some v ∧ Reach n (e₂.subst 0 v, σ') c) := by
  induction n generalizing e₁ σ with
  | zero => cases h; exact .inl ⟨e₁, σ, .refl _ _, rfl⟩
  | succ n ih =>
    cases h with
    | refl => exact .inl ⟨e₁, σ, .refl _ _, rfl⟩
    | step h₁ h₂ =>
      rcases step₂_letE_inv h₁ with ⟨e₁', σ', hs, rfl⟩ | ⟨a, v, rfl, hv, rfl⟩
      · rcases ih h₂ with ⟨e₁'', σ'', hs', rfl⟩ | ⟨a, v, σ'', hs', hv, hc⟩
        · exact .inl ⟨e₁'', σ'', .step hs hs', rfl⟩
        · exact .inr ⟨a, v, σ'', .step hs hs', hv, reach_up hc⟩
      · exact .inr ⟨a, v, σ, .refl _, hv, reach_up h₂⟩
where
  reach_up {n : Nat} {c S : Config} (h : Reach n c S) : Reach (n + 1) c S := by
    induction h with
    | refl => exact .refl _ _
    | step h1 _ ih => exact .step h1 ih

theorem rn_letE {k : Nat} {τ : Ty₂} {e₁ e₂ : Tm₂} {σ : Store} (h₁ : RN k (e₁, σ))
    (h₂ : ∀ a v σ', Steps₂ (e₁, σ) (.ret a, σ') → Atom.eval a = some v → RN k (e₂.subst 0 v, σ')) : RN k (.letE τ e₁ e₂, σ) := by
  intro i hi S hS
  rcases reach_letE hS with ⟨e₁', σ', hs, rfl⟩ | ⟨a, v, σ', hs, hv, hs'⟩
  · exact h₁ i hi (e₁', σ') hs
  · exact h₂ a v σ' hs hv i hi S hs'

/-- `jumpR`'s twin: a step forward from the one jump, a step back to the other, and the count is the same. -/
theorem jumpRN {k : Nat} {e : Tm₂} {a a' v : Atom₂} {σ : Store} (h : RN k (.app (.fix tunit tunit e) a', σ)) (ha : Atom.eval a = some v) (ha' : Atom.eval a' = some v)
    (hA : Atom.InR₂ a) : RN k (.app (.fix tunit tunit e) a, σ) := by
  cases k with
  | zero => exact fun i hi => absurd hi (Nat.not_lt_zero i)
  | succ k => exact rn_det1 (appInR hA) (det_app (.appFix rfl ha) σ) (rn_succ h (.pure (.appFix rfl ha')))

/-! ## 2. The rules that are renames -/

theorem rn_ret {k : Nat} {a : Atom₂} {σ : Store} (hh : Atom.InR₂ a) : RN k (.ret a, σ) := by
  intro i _ S hS
  cases hS with
  | refl => exact hh
  | step h₁ _ => exact absurd h₁ no_step_ret

theorem rn_ite_true {k : Nat} {a : Atom₂} {e₁ e₂ : Tm₂} {σ : Store} {c : Const} (ha : Atom.eval a = some (.const c)) (hb : S₂.toBool c = some true) (hh : Atom.InR₂ a)
    (h : RN k (e₁, σ)) : RN k (.ite a e₁ e₂, σ) := rn_det hh (det_ite (.iteT ha hb) σ) h

theorem rn_ite_false {k : Nat} {a : Atom₂} {e₁ e₂ : Tm₂} {σ : Store} {c : Const} (ha : Atom.eval a = some (.const c)) (hb : S₂.toBool c = some false) (hh : Atom.InR₂ a)
    (h : RN k (e₂, σ)) : RN k (.ite a e₁ e₂, σ) := rn_det hh (det_ite (.iteF ha hb) σ) h

theorem rn_letRet {k : Nat} {τ : Ty₂} {a v : Atom₂} {e₂ : Tm₂} {σ : Store} (ha : Atom.eval a = some v) (hh : Atom.InR₂ a)
    (h : RN k (e₂.subst 0 v, σ)) : RN k (.letE τ (.ret a) e₂, σ) := rn_det hh (det_letRet (.letRet ha) σ) h

theorem rn_mop {k : Nat} {q : MOp} {as : List Atom₂} {τ : Ty₂} {e : Tm₂} {σ : Store} {vs : List Atom₂} {c : Const} (hvs : Atom.evalL as = some vs)
    (hq : (VIRL1.constsOf vs).bind q.apply = some c) (hh : Atom.InRL₂ as) (h : RN k (e.subst 0 (.const c), σ)) : RN k (.letOp (.m q) as τ e, σ) :=
  rn_det hh (det_op hvs (by simp [opStep, hq])) h

theorem rn_iteB {k : Nat} {a : Atom₂} {e₁ e₂ : Tm₂} {σ : Store} (hh : Atom.InR₂ a) (h₁ : RN k (e₁, σ)) (h₂ : RN k (e₂, σ)) : RN k (.ite a e₁ e₂, σ) := by
  intro i hi S hS
  cases hS with
  | refl => exact hh
  | step h h' =>
    cases h with
    | pure hp =>
      cases hp with
      | iteT _ _ => exact h₁ _ (by omega) S h'
      | iteF _ _ => exact h₂ _ (by omega) S h'

theorem rn_ldR {k : Nat} {as : List Atom₂} {τ : Ty₂} {e : Tm₂} {σ : Store} {R : Finmap (fun _ : Int => Nat)} {p j : Int} {m : Nat} (hσ : σ.R = R) (hR : R.lookup p = some m)
    (hvs : Atom.evalL as = some [.const (.cap p), .const (.int j)]) (hh : Atom.InRL₂ as)
    (h : 0 ≤ j → j < (m : Int) → ∀ n : Int, RN k (e.subst 0 (.const (.int n)), σ)) : RN k (.letOp .load as τ e, σ) := by
  intro i hi S hS
  cases hS with
  | refl => exact hh
  | step h₁ h₂ =>
    cases h₁ with
    | pure h' => cases h'
    | op hvs' hop =>
      rw [hvs] at hvs'; cases hvs'
      simp only [opStep, Option.map_eq_some_iff, Prod.mk.injEq] at hop
      obtain ⟨n, hn, rfl, rfl⟩ := hop
      have hb := load_bound (m := m) hn (by rw [hσ]; exact hR)
      exact h hb.1 hb.2 n _ (by omega) S h₂

theorem rn_ld {k : Nat} {as : List Atom₂} {τ : Ty₂} {e : Tm₂} {σ : Store} {p j : Int} (hvs : Atom.evalL as = some [.const (.cap p), .const (.int j)]) (hh : Atom.InRL₂ as)
    (h : ∀ n : Int, RN k (e.subst 0 (.const (.int n)), σ)) : RN k (.letOp .load as τ e, σ) := by
  intro i hi S hS
  cases hS with
  | refl => exact hh
  | step h₁ h₂ =>
    cases h₁ with
    | pure h' => cases h'
    | op hvs' hop =>
      rw [hvs] at hvs'; cases hvs'
      simp only [opStep, Option.map_eq_some_iff, Prod.mk.injEq] at hop
      obtain ⟨n, -, rfl, rfl⟩ := hop
      exact h n _ (by omega) S h₂

theorem rn_stR {k : Nat} {as : List Atom₂} {τ : Ty₂} {e : Tm₂} {σ : Store} {R : Finmap (fun _ : Int => Nat)} {p j v : Int} (hσ : σ.R = R)
    (hvs : Atom.evalL as = some [.const (.cap p), .const (.int j), .const (.int v)]) (hh : Atom.InRL₂ as)
    (h : ∀ σ' : Store, σ'.R = R → RN k (e.subst 0 (.const (.cap p)), σ')) : RN k (.letOp .store as τ e, σ) := by
  intro i hi S hS
  cases hS with
  | refl => exact hh
  | step h₁ h₂ =>
    cases h₁ with
    | pure h' => cases h'
    | op hvs' hop =>
      rw [hvs] at hvs'; cases hvs'
      simp only [opStep, Option.map_eq_some_iff, Prod.mk.injEq] at hop
      obtain ⟨σ', hst, rfl, rfl⟩ := hop
      exact h σ' ((store_R hst).trans hσ) _ (by omega) S h₂

/-- `srcR_pj`'s twin: T's poison head. -/
theorem rn_pj {k : Nat} {τ τ₁ τ₂ : Ty₂} {c b : Atom₂} {rest : Tm₂} {σ : Store} (hc : Atom.InR₂ c)
    (helse : RN k (.letE τ₁ (.ret b) (.letOp .load [.var 0, .const (.int (-1))] τ₂ (.ret (.const (.int 0)))), σ)) (hrest : RN k (rest.subst 0 (.const (.int 0)), σ)) :
    RN k (.letE τ (.ite c (.ret (.const (.int 0))) (.letE τ₁ (.ret b) (.letOp .load [.var 0, .const (.int (-1))] τ₂ (.ret (.const (.int 0)))))) rest, σ) :=
  rn_letE (rn_iteB hc (rn_ret (inR_of_noPrim rfl)) helse) (fun a v σ' hs hv => by obtain ⟨rfl, rfl⟩ := pj_head_ret hs; cases hv; exact hrest)

theorem dispatchRN {k : Nat} {F v : Atom₂} {t : Nat} {σ : Store} (hv : Atom.eval (.fst (Atom.subst v 0 F)) = some (.const (.int t))) (hI : Atom.InR₂ (Atom.subst v 0 F)) :
    ∀ (bs : List Code) (m j : Nat) (d b : Code), bs[j]? = some b → t = m + j → RN k (((raiseT b).subst 0 v).subst 0 F, σ) → RN k (((raiseT (chain m bs d)).subst 0 v).subst 0 F, σ) := by
  intro bs
  induction bs with
  | nil => intro m j d b hb; simp at hb
  | cons b₀ bs ih =>
    intro m j d b hb ht h
    show RN k (.ite (.prim .eq [.fst (Atom.subst v 0 F), .const (.int m)]) (((raiseT b₀).subst 0 v).subst 0 F) (((raiseT (chain (m + 1) bs d)).subst 0 v).subst 0 F), σ)
    cases j with
    | zero =>
      simp at hb
      subst hb
      exact rn_ite_true (tag_eval hv m) (by simp [S₂, Const.toBool]; omega) (tagInR hv hI m) h
    | succ j =>
      simp at hb
      exact rn_ite_false (tag_eval hv m) (by simp [S₂, Const.toBool]; omega) (tagInR hv hI m) (ih (m + 1) j d b hb (by omega) h)

/-- `enterR`'s twin, and the one that spends a step: the block's body for k steps is the header for k + 1. -/
theorem enterRN {k : Nat} {D d : Code} {bs : List Code} {a v : Atom₂} {b : Code} {σ : Store} (t : Nat) (hD : D = chain 0 bs d) (ha : Atom.eval a = some v)
    (hv : Atom.eval (.fst (Atom.subst v 0 (.fix tunit tunit (raiseT D)))) = some (.const (.int t))) (hb : bs[t]? = some b)
    (hI : Atom.InR₂ (Atom.subst v 0 (.fix tunit tunit (raiseT D)))) (hA : Atom.InR₂ a)
    (h : RN k (((raiseT b).subst 0 v).subst 0 (.fix tunit tunit (raiseT D)), σ)) : RN (k + 1) (.app (.fix tunit tunit (raiseT D)) a, σ) := by
  have h' := dispatchRN (σ := σ) hv hI bs 0 t d b hb (by omega) h
  rw [← hD] at h'
  exact rn_det1 (appInR hA) (det_app (.appFix rfl ha) σ) h'

/-! ## 3. The state that faults is that load -/

open Brownfield.CJV Brownfield.TF
open Brownfield.CJM (minify)

theorem every_fault_behind (p : Int) (s : List Nat) (hT : Text s) (hn : minify s = none) (σ : Store) (hσ : RegionAt p (s.length + 1) (bufAt p (s ++ [0])) σ)
    (c : Config) (hs : Steps₂ (eCl p, σ) c) (hc : Faults c) :
    ∃ as τ e σ' g, c = (.letOp .load as τ e, σ') ∧ Atom.evalL as = some [.const (.cap p), .const (.int ((s.length : Int) + 1))] ∧ RegionAt p (s.length + 1) g σ' := by
  obtain ⟨c', hs', hc'⟩ := cj_run p s hT hn σ hσ
  obtain rfl := stuck_unique hs hs' hc.2 (loadOut_faults hc').2
  obtain ⟨as, τ, e, q, j, σ', rfl, hvs, -, hb, g, hg⟩ := hc'
  rw [store_empty_union_right] at *
  cases hb
  exact ⟨as, τ, e, σ', g, rfl, hvs, hg⟩

end Brownfield.R1058

#print axioms Brownfield.R1058.rn_letE
#print axioms Brownfield.R1058.jumpRN
#print axioms Brownfield.R1058.rn_stR
#print axioms Brownfield.R1058.rn_pj
#print axioms Brownfield.R1058.enterRN
#print axioms Brownfield.R1058.every_fault_behind
