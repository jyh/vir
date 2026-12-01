/-
  O95, the fixed-width modular layer (OBJECT-MODINT §4 M3), Lean arm. A program with NO layer operator is read exactly as
  before the layer. Every configuration it reaches has no layer operator (substitution, evaluation and each ⟶₂ step keep
  `Tm.noM`), and an ARITHMETIC fault always sits at a layer operator. So such a program never reaches an arithmetic fault, and
  for it Y5 says what it said before the layer: every reachable fault is an INDEX fault (`rt_triple_noM`).
-/
import VIRL2.Y5

namespace VIRL2
open VIRL1

/-- The layer's constructor of O. -/
def Op.isM : Op → Bool
  | .m _ => true
  | _ => false

mutual
/-- No layer operator anywhere in the atom, λ/fix bodies included. -/
def Atom.noM : Atom₂ → Bool
  | .var _ => true
  | .const _ => true
  | .prim _ as => Atom.noML as
  | .lam _ e => Tm.noM e
  | .fix _ _ e => Tm.noM e
  | .pair a₁ a₂ => Atom.noM a₁ && Atom.noM a₂
  | .fst a => Atom.noM a
  | .snd a => Atom.noM a
  | .inl _ a => Atom.noM a
  | .inr _ a => Atom.noM a
def Atom.noML : List Atom₂ → Bool
  | [] => true
  | a :: as => Atom.noM a && Atom.noML as
/-- No layer operator anywhere in the term. -/
def Tm.noM : Tm₂ → Bool
  | .ret a => Atom.noM a
  | .letE _ e₁ e₂ => Tm.noM e₁ && Tm.noM e₂
  | .letOp o as _ e => !o.isM && Atom.noML as && Tm.noM e
  | .app a₁ a₂ => Atom.noM a₁ && Atom.noM a₂
  | .ite a e₁ e₂ => Atom.noM a && Tm.noM e₁ && Tm.noM e₂
  | .case a e₁ e₂ => Atom.noM a && Tm.noM e₁ && Tm.noM e₂
end

mutual
theorem Atom.noM_subst : ∀ (a : Atom₂) (k : Nat) (v : Atom₂), Atom.noM a = true → Atom.noM v = true →
    Atom.noM (Atom.subst a k v) = true
  | .var n, k, v, _, hv => by
    simp only [Atom.subst]
    split
    · rfl
    · split
      · exact hv
      · rfl
  | .const _, _, _, _, _ => rfl
  | .prim _ as, k, v, ha, hv => by
    simp only [Atom.subst, Atom.noM] at ha ⊢; exact Atom.noML_subst as k v ha hv
  | .lam _ e, k, v, ha, hv => by
    simp only [Atom.subst, Atom.noM] at ha ⊢; exact Tm.noM_subst e (k + 1) v ha hv
  | .fix _ _ e, k, v, ha, hv => by
    simp only [Atom.subst, Atom.noM] at ha ⊢; exact Tm.noM_subst e (k + 2) v ha hv
  | .pair a₁ a₂, k, v, ha, hv => by
    simp only [Atom.subst, Atom.noM, Bool.and_eq_true] at ha ⊢
    exact ⟨Atom.noM_subst a₁ k v ha.1 hv, Atom.noM_subst a₂ k v ha.2 hv⟩
  | .fst a, k, v, ha, hv => by simp only [Atom.subst, Atom.noM] at ha ⊢; exact Atom.noM_subst a k v ha hv
  | .snd a, k, v, ha, hv => by simp only [Atom.subst, Atom.noM] at ha ⊢; exact Atom.noM_subst a k v ha hv
  | .inl _ a, k, v, ha, hv => by simp only [Atom.subst, Atom.noM] at ha ⊢; exact Atom.noM_subst a k v ha hv
  | .inr _ a, k, v, ha, hv => by simp only [Atom.subst, Atom.noM] at ha ⊢; exact Atom.noM_subst a k v ha hv
theorem Atom.noML_subst : ∀ (as : List Atom₂) (k : Nat) (v : Atom₂), Atom.noML as = true → Atom.noM v = true →
    Atom.noML (Atom.substL k v as) = true
  | [], _, _, _, _ => rfl
  | a :: as, k, v, ha, hv => by
    simp only [Atom.substL, Atom.noML, Bool.and_eq_true] at ha ⊢
    exact ⟨Atom.noM_subst a k v ha.1 hv, Atom.noML_subst as k v ha.2 hv⟩
theorem Tm.noM_subst : ∀ (e : Tm₂) (k : Nat) (v : Atom₂), Tm.noM e = true → Atom.noM v = true →
    Tm.noM (Tm.subst k v e) = true
  | .ret a, k, v, h, hv => by simp only [Tm.subst, Tm.noM] at h ⊢; exact Atom.noM_subst a k v h hv
  | .letE _ e₁ e₂, k, v, h, hv => by
    simp only [Tm.subst, Tm.noM, Bool.and_eq_true] at h ⊢
    exact ⟨Tm.noM_subst e₁ k v h.1 hv, Tm.noM_subst e₂ (k + 1) v h.2 hv⟩
  | .letOp o as _ e, k, v, h, hv => by
    simp only [Tm.subst, Tm.noM, Bool.and_eq_true] at h ⊢
    exact ⟨⟨h.1.1, Atom.noML_subst as k v h.1.2 hv⟩, Tm.noM_subst e (k + 1) v h.2 hv⟩
  | .app a₁ a₂, k, v, h, hv => by
    simp only [Tm.subst, Tm.noM, Bool.and_eq_true] at h ⊢
    exact ⟨Atom.noM_subst a₁ k v h.1 hv, Atom.noM_subst a₂ k v h.2 hv⟩
  | .ite a e₁ e₂, k, v, h, hv => by
    simp only [Tm.subst, Tm.noM, Bool.and_eq_true] at h ⊢
    exact ⟨⟨Atom.noM_subst a k v h.1.1 hv, Tm.noM_subst e₁ k v h.1.2 hv⟩, Tm.noM_subst e₂ k v h.2 hv⟩
  | .case a e₁ e₂, k, v, h, hv => by
    simp only [Tm.subst, Tm.noM, Bool.and_eq_true] at h ⊢
    exact ⟨⟨Atom.noM_subst a k v h.1.1 hv, Tm.noM_subst e₁ (k + 1) v h.1.2 hv⟩, Tm.noM_subst e₂ (k + 1) v h.2 hv⟩
end

/-- Evaluation keeps `noM`: a value is a constant, a λ/fix of the program's own text, or built from such. -/
theorem Atom.noM_eval : ∀ (a : Atom₂) {v : Atom₂}, Atom.noM a = true → Atom.eval a = some v → Atom.noM v = true
  | .var _, _, _, he => by simp [Atom.eval] at he
  | .const _, _, _, he => by simp [Atom.eval] at he; subst he; rfl
  | .prim _ _, _, _, he => by
    simp only [Atom.eval, Option.bind_eq_some_iff, Option.map_eq_some_iff] at he
    obtain ⟨_, _, _, _, _, _, rfl⟩ := he; rfl
  | .lam _ _, _, h, he => by simp [Atom.eval] at he; subst he; exact h
  | .fix _ _ _, _, h, he => by simp [Atom.eval] at he; subst he; exact h
  | .pair a₁ a₂, _, h, he => by
    simp only [Atom.eval, Option.bind_eq_some_iff, Option.map_eq_some_iff] at he
    obtain ⟨v₁, h₁, v₂, h₂, rfl⟩ := he
    simp only [Atom.noM, Bool.and_eq_true] at h ⊢
    exact ⟨Atom.noM_eval a₁ h.1 h₁, Atom.noM_eval a₂ h.2 h₂⟩
  | .fst a, _, h, he => by
    simp only [Atom.eval, Option.bind_eq_some_iff] at he
    obtain ⟨w, hw, hm⟩ := he
    have hw' := Atom.noM_eval a (by simpa [Atom.noM] using h) hw
    cases w <;> simp at hm
    subst hm; simp only [Atom.noM, Bool.and_eq_true] at hw'; exact hw'.1
  | .snd a, _, h, he => by
    simp only [Atom.eval, Option.bind_eq_some_iff] at he
    obtain ⟨w, hw, hm⟩ := he
    have hw' := Atom.noM_eval a (by simpa [Atom.noM] using h) hw
    cases w <;> simp at hm
    subst hm; simp only [Atom.noM, Bool.and_eq_true] at hw'; exact hw'.2
  | .inl _ a, _, h, he => by
    simp only [Atom.eval, Option.map_eq_some_iff] at he
    obtain ⟨w, hw, rfl⟩ := he
    simp only [Atom.noM]
    exact Atom.noM_eval a (by simpa [Atom.noM] using h) hw
  | .inr _ a, _, h, he => by
    simp only [Atom.eval, Option.map_eq_some_iff] at he
    obtain ⟨w, hw, rfl⟩ := he
    simp only [Atom.noM]
    exact Atom.noM_eval a (by simpa [Atom.noM] using h) hw

/-- L1's steps at Σ₂ keep `noM`. -/
theorem Step.noM : ∀ {e e' : Tm₂}, Step e e' → Tm.noM e = true → Tm.noM e' = true
  | _, _, .letRet hv, h => by
    simp only [Tm.noM, Bool.and_eq_true] at h
    exact Tm.noM_subst _ 0 _ h.2 (Atom.noM_eval _ h.1 hv)
  | _, _, .letStep hs, h => by
    simp only [Tm.noM, Bool.and_eq_true] at h ⊢
    exact ⟨Step.noM hs h.1, h.2⟩
  | _, _, .appLam h₁ h₂, h => by
    simp only [Tm.noM, Bool.and_eq_true] at h
    have hl := Atom.noM_eval _ h.1 h₁
    simp only [Atom.noM] at hl
    exact Tm.noM_subst _ 0 _ hl (Atom.noM_eval _ h.2 h₂)
  | _, _, .appFix h₁ h₂, h => by
    simp only [Tm.noM, Bool.and_eq_true] at h
    have hf := Atom.noM_eval _ h.1 h₁
    have hb := hf
    simp only [Atom.noM] at hb
    exact Tm.noM_subst _ 0 _ (Tm.noM_subst _ 0 _ hb (Atom.noM_eval _ h.2 h₂)) hf
  | _, _, .iteT _ _, h => by simp only [Tm.noM, Bool.and_eq_true] at h; exact h.1.2
  | _, _, .iteF _ _, h => by simp only [Tm.noM, Bool.and_eq_true] at h; exact h.2
  | _, _, .caseL hv, h => by
    simp only [Tm.noM, Bool.and_eq_true] at h
    have hi := Atom.noM_eval _ h.1.1 hv
    exact Tm.noM_subst _ 0 _ h.1.2 (by simpa only [Atom.noM] using hi)
  | _, _, .caseR hv, h => by
    simp only [Tm.noM, Bool.and_eq_true] at h
    have hi := Atom.noM_eval _ h.1.1 hv
    exact Tm.noM_subst _ 0 _ h.2 (by simpa only [Atom.noM] using hi)

/-- A region operation answers a CONSTANT. -/
theorem opStep_const {o : Op} {vs : List Atom₂} {σ v σ'} (h : opStep o vs σ = some (v, σ')) : ∃ c, v = .const c := by
  unfold opStep at h
  split at h <;> (try simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h) <;>
    first
    | (obtain ⟨_, _, h1, _⟩ := h; exact ⟨_, h1.symm⟩)
    | (obtain ⟨_, h1, _⟩ := h; exact ⟨_, h1.symm⟩)
    | simp at h

/-- ⟶₂ keeps `noM`. -/
theorem Step₂.noM : ∀ {c c' : Config}, Step₂ c c' → Tm.noM c.1 = true → Tm.noM c'.1 = true
  | _, _, .pure hs, h => Step.noM hs h
  | _, _, .letStep hs, h => by
    simp only [Tm.noM, Bool.and_eq_true] at h ⊢
    exact ⟨Step₂.noM hs h.1, h.2⟩
  | _, _, .op _ hop, h => by
    simp only [Tm.noM, Bool.and_eq_true] at h
    obtain ⟨c, rfl⟩ := opStep_const hop
    exact Tm.noM_subst _ 0 _ h.2 rfl

theorem Steps₂.noM : ∀ {c c' : Config}, Steps₂ c c' → Tm.noM c.1 = true → Tm.noM c'.1 = true
  | _, _, .refl _, h => h
  | _, _, .step hs hss, h => Steps₂.noM hss (Step₂.noM hs h)

/-- An arithmetic fault sits at a layer operator. -/
theorem ArithFault.not_noM : ∀ {c : Config}, ArithFault c → Tm.noM c.1 = false
  | _, .mop _ _ => by simp [Tm.noM, Op.isM]
  | _, .letE h => by simp [Tm.noM, ArithFault.not_noM h]

/-- M3: a program with no layer operator never reaches an arithmetic fault. -/
theorem noM_no_arith {e : Tm₂} {σ : Store} {c : Config} (h : Tm.noM e = true) (hs : Steps₂ (e, σ) c) : ¬ ArithFault c :=
  fun ha => by have := Steps₂.noM hs h; rw [ArithFault.not_noM ha] at this; exact Bool.false_ne_true this

/-- M3, Y5 as it read before the layer: for a runtime-typed program with no layer operator, every reachable fault is an
  INDEX fault. -/
theorem rt_triple_noM {Ω : List Int} {e : Tm₂} {τ : Ty₂} (ht : RT [] [] Ω e τ) (hm : Tm.noM e = true) :
    ∀ σ σf, OwnAll Ω σ → Store.Disj σ σf → Store.WF (σ ⊎ σf) →
      ∀ c, Steps₂ (e, σ ⊎ σf) c → ¬ (Faults c ∧ ¬ IndexFault c) := by
  intro σ σf ho hd hwf c hc ⟨hf, hnif⟩
  exact (rt_triple ht σ σf ho hd hwf).1 c hc ⟨hf, hnif, noM_no_arith hm hc⟩

end VIRL2
