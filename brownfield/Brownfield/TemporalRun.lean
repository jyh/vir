/-
  BROWNFIELD, STATUS-vir row 474: the RUN-LEVEL half of the temporal-safety check (Temporal.lean stated it as a paper argument).
  `after_free`: if a program satisfies `Tm.ft`, then in ANY L2 run (any store), every configuration reachable after a `free` step is a
  `ret` or another `free`. So after the first `free`, no `alloc` (no base is reused), no `load` or `store` (no access through any cap),
  and no `app`, `ite` or `case` step occurs. `sum_after_free` instantiates it for T's term for sum_copy, for every argument.
  The proof: `Tm.ft` and `Tm.chain` are preserved by substitution of a value whose function bodies satisfy `ft` (every value a run
  produces does: atom evaluation keeps `ftA`, and every O₂ result is a constant), so `ft` holds along the whole run, and `chain`
  holds from the first `free` on.
-/
import Brownfield.Temporal
import Brownfield.Green

namespace Brownfield
open VIRC VIRL1 VIRL2

/-! ## Substitution keeps `ftA`, `ft` and `chain`. -/
mutual
theorem ftA_subst : ∀ (a : Atom₂) (k : Nat) (v : Atom₂), Atom.ftA a = true → Atom.ftA v = true → Atom.ftA (a.subst k v) = true
  | .var n, k, v, _, hv => by
      simp only [Atom.subst]
      split
      · rfl
      · split
        · exact hv
        · rfl
  | .const _, _, _, _, _ => rfl
  | .prim _ as, k, v, h, hv => by
      simp only [Atom.ftA] at h; simp only [Atom.subst, Atom.ftA]; exact ftL_subst as k v h hv
  | .lam _ e, k, v, h, hv => by
      simp only [Atom.ftA] at h; simp only [Atom.subst, Atom.ftA]; exact ft_subst e (k + 1) v h hv
  | .fix _ _ e, k, v, h, hv => by
      simp only [Atom.ftA] at h; simp only [Atom.subst, Atom.ftA]; exact ft_subst e (k + 2) v h hv
  | .pair a₁ a₂, k, v, h, hv => by
      simp only [Atom.ftA, Bool.and_eq_true] at h; simp only [Atom.subst, Atom.ftA, Bool.and_eq_true]
      exact ⟨ftA_subst a₁ k v h.1 hv, ftA_subst a₂ k v h.2 hv⟩
  | .fst a, k, v, h, hv => by simp only [Atom.ftA] at h; simp only [Atom.subst, Atom.ftA]; exact ftA_subst a k v h hv
  | .snd a, k, v, h, hv => by simp only [Atom.ftA] at h; simp only [Atom.subst, Atom.ftA]; exact ftA_subst a k v h hv
  | .inl _ a, k, v, h, hv => by simp only [Atom.ftA] at h; simp only [Atom.subst, Atom.ftA]; exact ftA_subst a k v h hv
  | .inr _ a, k, v, h, hv => by simp only [Atom.ftA] at h; simp only [Atom.subst, Atom.ftA]; exact ftA_subst a k v h hv
theorem ftL_subst : ∀ (as : List Atom₂) (k : Nat) (v : Atom₂), Atom.ftL as = true → Atom.ftA v = true →
    Atom.ftL (Atom.substL k v as) = true
  | [], _, _, _, _ => rfl
  | a :: as, k, v, h, hv => by
      simp only [Atom.ftL, Bool.and_eq_true] at h; simp only [Atom.substL, Atom.ftL, Bool.and_eq_true]
      exact ⟨ftA_subst a k v h.1 hv, ftL_subst as k v h.2 hv⟩
theorem ft_subst : ∀ (e : Tm₂) (k : Nat) (v : Atom₂), Tm.ft e = true → Atom.ftA v = true → Tm.ft (e.subst k v) = true
  | .ret a, k, v, h, hv => by simp only [Tm.ft] at h; simp only [Tm.subst, Tm.ft]; exact ftA_subst a k v h hv
  | .letE _ (.ret a) e₂, k, v, h, hv => by
      simp only [Tm.ft, Bool.and_eq_true] at h; simp only [Tm.subst, Tm.ft, Bool.and_eq_true]
      exact ⟨ftA_subst a k v h.1 hv, ft_subst e₂ (k + 1) v h.2 hv⟩
  | .letE _ (.letE _ _ _) _, _, _, h, _ => by simp [Tm.ft] at h
  | .letE _ (.letOp _ _ _ _) _, _, _, h, _ => by simp [Tm.ft] at h
  | .letE _ (.app _ _) _, _, _, h, _ => by simp [Tm.ft] at h
  | .letE _ (.ite _ _ _) _, _, _, h, _ => by simp [Tm.ft] at h
  | .letE _ (.case _ _ _) _, _, _, h, _ => by simp [Tm.ft] at h
  | .letOp .free as _ e, k, v, h, hv => by
      simp only [Tm.ft, Bool.and_eq_true] at h; simp only [Tm.subst, Tm.ft, Bool.and_eq_true]
      exact ⟨ftL_subst as k v h.1 hv, chain_subst e (k + 1) v h.2 hv⟩
  | .letOp .alloc as _ e, k, v, h, hv => by
      simp [Tm.ft] at h; simp only [Tm.subst]; simp only [Tm.ft, Bool.and_eq_true]
      exact ⟨ftL_subst as k v h.1 hv, ft_subst e (k + 1) v h.2 hv⟩
  | .letOp .load as _ e, k, v, h, hv => by
      simp [Tm.ft] at h; simp only [Tm.subst]; simp only [Tm.ft, Bool.and_eq_true]
      exact ⟨ftL_subst as k v h.1 hv, ft_subst e (k + 1) v h.2 hv⟩
  | .letOp .store as _ e, k, v, h, hv => by
      simp [Tm.ft] at h; simp only [Tm.subst]; simp only [Tm.ft, Bool.and_eq_true]
      exact ⟨ftL_subst as k v h.1 hv, ft_subst e (k + 1) v h.2 hv⟩
  -- O111 item 2's base (PREDICTIONS-T-LAYER, bf-026): the fixed-width layer's `Op.m`, the `load` case's body.
  | .letOp (.m _) as _ e, k, v, h, hv => by
      simp [Tm.ft] at h; simp only [Tm.subst]; simp only [Tm.ft, Bool.and_eq_true]
      exact ⟨ftL_subst as k v h.1 hv, ft_subst e (k + 1) v h.2 hv⟩
  | .app a₁ a₂, k, v, h, hv => by
      simp only [Tm.ft, Bool.and_eq_true] at h; simp only [Tm.subst, Tm.ft, Bool.and_eq_true]
      exact ⟨ftA_subst a₁ k v h.1 hv, ftA_subst a₂ k v h.2 hv⟩
  | .ite a e₁ e₂, k, v, h, hv => by
      simp only [Tm.ft, Bool.and_eq_true] at h; simp only [Tm.subst, Tm.ft, Bool.and_eq_true]
      exact ⟨⟨ftA_subst a k v h.1.1 hv, ft_subst e₁ k v h.1.2 hv⟩, ft_subst e₂ k v h.2 hv⟩
  | .case a e₁ e₂, k, v, h, hv => by
      simp only [Tm.ft, Bool.and_eq_true] at h; simp only [Tm.subst, Tm.ft, Bool.and_eq_true]
      exact ⟨⟨ftA_subst a k v h.1.1 hv, ft_subst e₁ (k + 1) v h.1.2 hv⟩, ft_subst e₂ (k + 1) v h.2 hv⟩
theorem chain_subst : ∀ (e : Tm₂) (k : Nat) (v : Atom₂), Tm.chain e = true → Atom.ftA v = true →
    Tm.chain (e.subst k v) = true
  | .ret a, k, v, h, hv => by simp only [Tm.chain] at h; simp only [Tm.subst, Tm.chain]; exact ftA_subst a k v h hv
  | .letOp .free as _ e, k, v, h, hv => by
      simp only [Tm.chain, Bool.and_eq_true] at h; simp only [Tm.subst, Tm.chain, Bool.and_eq_true]
      exact ⟨ftL_subst as k v h.1 hv, chain_subst e (k + 1) v h.2 hv⟩
  | .letOp .alloc _ _ _, _, _, h, _ => by simp [Tm.chain] at h
  | .letOp .load _ _ _, _, _, h, _ => by simp [Tm.chain] at h
  | .letOp .store _ _ _, _, _, h, _ => by simp [Tm.chain] at h
  | .letE _ _ _, _, _, h, _ => by simp [Tm.chain] at h
  | .app _ _, _, _, h, _ => by simp [Tm.chain] at h
  | .ite _ _ _, _, _, h, _ => by simp [Tm.chain] at h
  | .case _ _ _, _, _, h, _ => by simp [Tm.chain] at h
end

/-! ## Every value a run produces keeps `ftA`. -/
mutual
theorem ftA_eval : ∀ (a : Atom₂) {v : Atom₂}, Atom.eval a = some v → Atom.ftA a = true → Atom.ftA v = true
  | .var _, _, h, _ => by simp [Atom.eval] at h
  | .const _, _, h, _ => by simp only [Atom.eval, Option.some.injEq] at h; subst h; rfl
  | .prim _ _, _, h, _ => by
      simp only [Atom.eval, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨_, _, _, _, _, _, rfl⟩ := h; rfl
  | .lam _ _, _, h, ha => by simp only [Atom.eval, Option.some.injEq] at h; subst h; exact ha
  | .fix _ _ _, _, h, ha => by simp only [Atom.eval, Option.some.injEq] at h; subst h; exact ha
  | .pair a₁ a₂, _, h, ha => by
      simp only [Atom.ftA, Bool.and_eq_true] at ha
      simp only [Atom.eval, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨v₁, h₁, v₂, h₂, rfl⟩ := h
      simp only [Atom.ftA, Bool.and_eq_true]; exact ⟨ftA_eval a₁ h₁ ha.1, ftA_eval a₂ h₂ ha.2⟩
  | .fst a, _, h, ha => by
      simp only [Atom.ftA] at ha
      simp only [Atom.eval, Option.bind_eq_some_iff] at h
      obtain ⟨w, hw, hm⟩ := h
      have hw' := ftA_eval a hw ha
      cases w <;> simp_all [Atom.ftA]
  | .snd a, _, h, ha => by
      simp only [Atom.ftA] at ha
      simp only [Atom.eval, Option.bind_eq_some_iff] at h
      obtain ⟨w, hw, hm⟩ := h
      have hw' := ftA_eval a hw ha
      cases w <;> simp_all [Atom.ftA]
  | .inl _ a, _, h, ha => by
      simp only [Atom.ftA] at ha
      simp only [Atom.eval, Option.map_eq_some_iff] at h
      obtain ⟨w, hw, rfl⟩ := h
      simp only [Atom.ftA]; exact ftA_eval a hw ha
  | .inr _ a, _, h, ha => by
      simp only [Atom.ftA] at ha
      simp only [Atom.eval, Option.map_eq_some_iff] at h
      obtain ⟨w, hw, rfl⟩ := h
      simp only [Atom.ftA]; exact ftA_eval a hw ha
end

/-- Every O₂ result is a constant. -/
theorem opStep_ftA {o : Op} {vs : List Atom₂} {σ σ' : Store} {v : Atom₂} (h : opStep o vs σ = some (v, σ')) :
    Atom.ftA v = true := by
  unfold opStep at h
  split at h
  all_goals first
    | (cases h; done)
    | (obtain ⟨_, -, h⟩ := Option.map_eq_some_iff.mp h
       simp only [Prod.mk.injEq] at h
       rw [← h.1]; rfl)

theorem chain_ft : ∀ (e : Tm₂), Tm.chain e = true → Tm.ft e = true
  | .ret _, h => by simpa [Tm.chain, Tm.ft] using h
  | .letOp .free _ _ _, h => by simpa [Tm.chain, Tm.ft] using h
  | .letOp .alloc _ _ _, h => by simp [Tm.chain] at h
  | .letOp .load _ _ _, h => by simp [Tm.chain] at h
  | .letOp .store _ _ _, h => by simp [Tm.chain] at h
  | .letE _ _ _, h => by simp [Tm.chain] at h
  | .app _ _, h => by simp [Tm.chain] at h
  | .ite _ _ _, h => by simp [Tm.chain] at h
  | .case _ _ _, h => by simp [Tm.chain] at h

/-! ## One step keeps `ft`; one step keeps `chain`. -/
theorem ft_step {e e' : Tm₂} {σ σ' : Store} (h : Step₂ (e, σ) (e', σ')) (hf : Tm.ft e = true) : Tm.ft e' = true := by
  cases h with
  | pure hs =>
    cases hs with
    | letRet hev =>
      simp only [Tm.ft, Bool.and_eq_true] at hf
      exact ft_subst _ 0 _ hf.2 (ftA_eval _ hev hf.1)
    | letStep hs1 =>
      rename_i e₁ _ _
      cases e₁ <;> first | (cases hs1; done) | simp [Tm.ft] at hf
    | appLam h1 h2 =>
      simp only [Tm.ft, Bool.and_eq_true] at hf
      have he := ftA_eval _ h1 hf.1
      simp only [Atom.ftA] at he
      exact ft_subst _ 0 _ he (ftA_eval _ h2 hf.2)
    | appFix h1 h2 =>
      simp only [Tm.ft, Bool.and_eq_true] at hf
      have he := ftA_eval _ h1 hf.1
      have hfix := he
      simp only [Atom.ftA] at he
      exact ft_subst _ 0 _ (ft_subst _ 0 _ he (ftA_eval _ h2 hf.2)) hfix
    | iteT _ _ => simp only [Tm.ft, Bool.and_eq_true] at hf; exact hf.1.2
    | iteF _ _ => simp only [Tm.ft, Bool.and_eq_true] at hf; exact hf.2
    | caseL h1 =>
      simp only [Tm.ft, Bool.and_eq_true] at hf
      have hv := ftA_eval _ h1 hf.1.1
      simp only [Atom.ftA] at hv
      exact ft_subst _ 0 _ hf.1.2 hv
    | caseR h1 =>
      simp only [Tm.ft, Bool.and_eq_true] at hf
      have hv := ftA_eval _ h1 hf.1.1
      simp only [Atom.ftA] at hv
      exact ft_subst _ 0 _ hf.2 hv
  | letStep h1 =>
    rename_i e₁ _ _
    cases e₁ <;> first | exact (no_step_ret h1).elim | simp [Tm.ft] at hf
  | op hev hop =>
    rename_i o _ _ _ _ _
    have hv := opStep_ftA hop
    cases o <;> simp [Tm.ft] at hf
    case free => exact ft_subst _ 0 _ (chain_ft _ hf.2) hv
    all_goals exact ft_subst _ 0 _ hf.2 hv

theorem chain_step {e e' : Tm₂} {σ σ' : Store} (h : Step₂ (e, σ) (e', σ')) (hc : Tm.chain e = true) :
    Tm.chain e' = true := by
  cases h with
  | pure hs => cases hs <;> simp [Tm.chain] at hc
  | letStep _ => simp [Tm.chain] at hc
  | op hev hop =>
    rename_i o _ _ _ _ _
    have hv := opStep_ftA hop
    cases o <;> simp [Tm.chain] at hc
    exact chain_subst _ 0 _ hc.2 hv

theorem ft_steps {c c' : Config} (h : Steps₂ c c') (hf : Tm.ft c.1 = true) : Tm.ft c'.1 = true := by
  induction h with
  | refl _ => exact hf
  | step hs _ ih =>
    rename_i c₁ c₂ _
    obtain ⟨t₁, s₁⟩ := c₁; obtain ⟨t₂, s₂⟩ := c₂
    exact ih (ft_step hs hf)

theorem chain_steps {c c' : Config} (h : Steps₂ c c') (hc : Tm.chain c.1 = true) : Tm.chain c'.1 = true := by
  induction h with
  | refl _ => exact hc
  | step hs _ ih =>
    rename_i c₁ c₂ _
    obtain ⟨t₁, s₁⟩ := c₁; obtain ⟨t₂, s₂⟩ := c₂
    exact ih (chain_step hs hc)

theorem chain_shape : ∀ (t : Tm₂), Tm.chain t = true → (∃ a, t = .ret a) ∨ (∃ as τ k, t = .letOp .free as τ k)
  | .ret a, _ => .inl ⟨a, rfl⟩
  | .letOp .free as τ k, _ => .inr ⟨as, τ, k, rfl⟩
  | .letOp .alloc _ _ _, h => by simp [Tm.chain] at h
  | .letOp .load _ _ _, h => by simp [Tm.chain] at h
  | .letOp .store _ _ _, h => by simp [Tm.chain] at h
  | .letE _ _ _, h => by simp [Tm.chain] at h
  | .app _ _, h => by simp [Tm.chain] at h
  | .ite _ _ _, h => by simp [Tm.chain] at h
  | .case _ _ _, h => by simp [Tm.chain] at h

/-- Row 474, the run-level temporal theorem: for a program satisfying `Tm.ft`, in any L2 run from any store, every configuration
reachable after a `free` step is a `ret` or another `free`. -/
theorem after_free {e : Tm₂} {σ : Store} {as : List Atom₂} {τ : Ty₂} {k : Tm₂} {σ₁ : Store} {c₂ c₃ : Config}
    (hf : Tm.ft e = true) (h1 : Steps₂ (e, σ) (.letOp .free as τ k, σ₁)) (h2 : Step₂ (.letOp .free as τ k, σ₁) c₂)
    (h3 : Steps₂ c₂ c₃) : (∃ a, c₃.1 = .ret a) ∨ (∃ as' τ' k', c₃.1 = .letOp .free as' τ' k') := by
  have hft : Tm.ft (Tm.letOp Op.free as τ k) = true := ft_steps h1 hf
  have hc : Tm.chain (Tm.letOp Op.free as τ k) = true := by simpa [Tm.ft, Tm.chain] using hft
  obtain ⟨t₂, s₂⟩ := c₂
  exact chain_shape _ (chain_steps h3 (chain_step h2 hc))

/-- For T's term for sum_copy, for every argument and every store: after the first `free`, only `free`s and the final `ret`. -/
theorem sum_after_free (p n : Int) {σ : Store} {as : List Atom₂} {τ : Ty₂} {k : Tm₂} {σ₁ : Store} {c₂ c₃ : Config}
    (h1 : Steps₂ (eSum p n, σ) (.letOp .free as τ k, σ₁)) (h2 : Step₂ (.letOp .free as τ k, σ₁) c₂) (h3 : Steps₂ c₂ c₃) :
    (∃ a, c₃.1 = .ret a) ∨ (∃ as' τ' k', c₃.1 = .letOp .free as' τ' k') :=
  after_free (ft_sum p n) h1 h2 h3

end Brownfield

#print axioms Brownfield.after_free
#print axioms Brownfield.sum_after_free
