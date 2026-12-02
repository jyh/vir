/-
  STATUS-vir row 570 (PREDICTIONS-S2B-TYPED, SURVEY-S2B-TYPING §4 part (ii)): a TypingB derivation for crc32_z's cap-var term.
  `raiseT` annotates every binder `tunit`, so the lifted term is re-annotated first (`retypeT`: a letOp by its operator, a letE by
  `inferT` of its bound term, the one fix by its argument tuple and `bits 64`). Then a Bool checker for TypingB (`checkT`), proved
  sound, types it by kernel evaluation.
-/
import Brownfield.S2B.TypingB
import Brownfield.GreenCrc32Cv
import VIRC.Infer

namespace Brownfield.S2BT
open VIRC VIRL1 VIRL2

/-- The type a `letOp` binds, read off its operator (TypingB's alloc/load/store/free/mop rules). -/
def opTy : Op → Ty₂
  | .alloc => tcap
  | .load => tint
  | .store => tcap
  | .free => tunit
  | .m q => .base q.res

mutual
/-- Re-annotate an atom: every fix gets `fx`; lam/inl/inr keep their own annotations. -/
def retypeA (fx : Ty₂ × Ty₂) (Γ : Ctx S₂) : Atom₂ → Atom₂
  | .var n => .var n
  | .const c => .const c
  | .prim p as => .prim p (retypeL fx Γ as)
  | .lam τ e => .lam τ (retypeT fx (τ :: Γ) e)
  | .fix _ _ e => .fix fx.1 fx.2 (retypeT fx (fx.1 :: .arr fx.1 fx.2 :: Γ) e)
  | .pair a b => .pair (retypeA fx Γ a) (retypeA fx Γ b)
  | .fst a => .fst (retypeA fx Γ a)
  | .snd a => .snd (retypeA fx Γ a)
  | .inl τ a => .inl τ (retypeA fx Γ a)
  | .inr τ a => .inr τ (retypeA fx Γ a)
def retypeL (fx : Ty₂ × Ty₂) (Γ : Ctx S₂) : List Atom₂ → List Atom₂
  | [] => []
  | a :: as => retypeA fx Γ a :: retypeL fx Γ as
/-- Re-annotate a term: a letOp by `opTy`, a letE by `inferT` of its re-annotated bound term. -/
def retypeT (fx : Ty₂ × Ty₂) (Γ : Ctx S₂) : Tm₂ → Tm₂
  | .ret a => .ret (retypeA fx Γ a)
  | .letE _ e₁ e₂ =>
      .letE ((inferT Γ (retypeT fx Γ e₁)).getD tunit) (retypeT fx Γ e₁)
        (retypeT fx ((inferT Γ (retypeT fx Γ e₁)).getD tunit :: Γ) e₂)
  | .letOp o as _ e => .letOp o (retypeL fx Γ as) (opTy o) (retypeT fx (opTy o :: Γ) e)
  | .app a₁ a₂ => .app (retypeA fx Γ a₁) (retypeA fx Γ a₂)
  | .ite a e₁ e₂ => .ite (retypeA fx Γ a) (retypeT fx Γ e₁) (retypeT fx Γ e₂)
  | .case a e₁ e₂ => .case (retypeA fx Γ a) (retypeT fx Γ e₁) (retypeT fx Γ e₂)
end

/-- A load's operands: a cap-typed variable the mask owns, then the index. -/
def loadOk (Γ : Ctx S₂) (Δ : List Bool) : List Atom₂ → Bool
  | [.var n, _] => decide (Γ[n]? = some tcap) && decide (Δ[n]? = some true)
  | _ => false

mutual
def checkA (Γ : Ctx S₂) : Atom₂ → Ty₂ → Bool
  | .var n, τ => decide (Γ[n]? = some τ)
  | .const (.int _), τ => decide (τ = tint)
  | .const (.bool _), τ => decide (τ = tbool)
  | .const .unit, τ => decide (τ = tunit)
  | .const (.bits w _), τ => decide (τ = .base (.bits w))
  | .const (.cap _), _ => false
  | .prim p as, τ => decide (τ = .base (S₂.pRes p)) && checkL Γ as ((S₂.pArgs p).map .base)
  | .lam _ _, _ => false
  | .fix τ₁ τ₂ e, τ => decide (τ = .arr τ₁ τ₂) && checkT (τ₁ :: .arr τ₁ τ₂ :: Γ) (List.replicate (Γ.length + 2) false) e τ₂
  | .pair a₁ a₂, τ => match τ with
      | .prod τ₁ τ₂ => checkA Γ a₁ τ₁ && checkA Γ a₂ τ₂
      | _ => false
  | .fst a, τ => match inferA Γ a with
      | some (.prod τ₁ τ₂) => decide (τ = τ₁) && checkA Γ a (.prod τ₁ τ₂)
      | _ => false
  | .snd a, τ => match inferA Γ a with
      | some (.prod τ₁ τ₂) => decide (τ = τ₂) && checkA Γ a (.prod τ₁ τ₂)
      | _ => false
  | .inl _ _, _ => false
  | .inr _ _, _ => false
def checkL (Γ : Ctx S₂) : List Atom₂ → List Ty₂ → Bool
  | [], [] => true
  | a :: as, τ :: τs => checkA Γ a τ && checkL Γ as τs
  | _, _ => false
def checkT (Γ : Ctx S₂) (Δ : List Bool) : Tm₂ → Ty₂ → Bool
  | .ret a, τ => checkA Γ a τ
  | .letE τ₁ e₁ e₂, τ => checkT Γ Δ e₁ τ₁ && checkT (τ₁ :: Γ) (decide (τ₁ = tcap) :: Δ) e₂ τ
  | .letOp .load as τ' e, τ =>
      decide (τ' = tint) && loadOk Γ Δ as && checkL Γ as [tcap, tint] && checkT (tint :: Γ) (false :: Δ) e τ
  | .letOp (.m q) as τ' e, τ =>
      decide (τ' = .base q.res) && checkL Γ as (q.args.map Ty.base) && checkT (.base q.res :: Γ) (false :: Δ) e τ
  | .letOp _ _ _ _, _ => false
  | .app a₁ a₂, τ => match inferA Γ a₁ with
      | some (.arr τ₁ τ₂) => decide (τ = τ₂) && checkA Γ a₁ (.arr τ₁ τ₂) && checkA Γ a₂ τ₁
      | _ => false
  | .ite a e₁ e₂, τ => checkA Γ a tbool && checkT Γ Δ e₁ τ && checkT Γ Δ e₂ τ
  | .case _ _ _, _ => false
end

theorem splitB_refl : ∀ Δ : List Bool, SplitB Δ Δ Δ
  | [] => .nil
  | true :: Δ => .both (splitB_refl Δ)
  | false :: Δ => .none (splitB_refl Δ)

mutual
theorem checkA_sound : ∀ (Γ : Ctx S₂) (a : Atom₂) (τ : Ty₂), checkA Γ a τ = true → HasTypeAB Γ a τ
  | Γ, .var n, τ, h => by
      simp only [checkA, decide_eq_true_eq] at h
      exact .var h rfl
  | Γ, .const (.int _), τ, h => by
      simp only [checkA, decide_eq_true_eq] at h
      subst h; exact .int
  | Γ, .const (.bool _), τ, h => by
      simp only [checkA, decide_eq_true_eq] at h
      subst h; exact .bool
  | Γ, .const .unit, τ, h => by
      simp only [checkA, decide_eq_true_eq] at h
      subst h; exact .unit
  | Γ, .const (.bits _ _), τ, h => by
      simp only [checkA, decide_eq_true_eq] at h
      subst h; exact .bits
  | Γ, .const (.cap _), τ, h => by simp [checkA] at h
  | Γ, .prim p as, τ, h => by
      simp only [checkA, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨rfl, hl⟩ := h
      exact .prim (checkL_sound Γ as _ hl)
  | Γ, .lam _ _, τ, h => by simp [checkA] at h
  | Γ, .fix τ₁ τ₂ e, τ, h => by
      simp only [checkA, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨rfl, hb⟩ := h
      exact .fix rfl rfl trivial (by simp) (checkT_sound _ _ e τ₂ hb)
  | Γ, .pair a₁ a₂, τ, h => by
      cases τ with
      | prod τ₁ τ₂ =>
          simp only [checkA, Bool.and_eq_true] at h
          exact .pair (checkA_sound Γ a₁ τ₁ h.1) (checkA_sound Γ a₂ τ₂ h.2)
      | base _ => simp [checkA] at h
      | arr _ _ => simp [checkA] at h
      | sum _ _ => simp [checkA] at h
  | Γ, .fst a, τ, h => by
      simp only [checkA] at h
      split at h
      next τ₁ τ₂ _ =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨rfl, ha⟩ := h
        exact .fst (checkA_sound Γ a _ ha)
      next => simp at h
  | Γ, .snd a, τ, h => by
      simp only [checkA] at h
      split at h
      next τ₁ τ₂ _ =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨rfl, ha⟩ := h
        exact .snd (checkA_sound Γ a _ ha)
      next => simp at h
  | Γ, .inl _ _, τ, h => by simp [checkA] at h
  | Γ, .inr _ _, τ, h => by simp [checkA] at h
theorem checkL_sound : ∀ (Γ : Ctx S₂) (as : List Atom₂) (τs : List Ty₂), checkL Γ as τs = true → HasTypeLB Γ as τs
  | Γ, [], [], _ => .nil
  | Γ, a :: as, τ :: τs, h => by
      simp only [checkL, Bool.and_eq_true] at h
      exact .cons (checkA_sound Γ a τ h.1) (checkL_sound Γ as τs h.2)
  | Γ, [], _ :: _, h => by simp [checkL] at h
  | Γ, _ :: _, [], h => by simp [checkL] at h
theorem checkT_sound : ∀ (Γ : Ctx S₂) (Δ : List Bool) (e : Tm₂) (τ : Ty₂), checkT Γ Δ e τ = true → HasTypeB Γ Δ e τ
  | Γ, Δ, .ret a, τ, h => by
      simp only [checkT] at h
      exact .ret trivial (checkA_sound Γ a τ h)
  | Γ, Δ, .letE τ₁ e₁ e₂, τ, h => by
      simp only [checkT, Bool.and_eq_true] at h
      exact .letE (splitB_refl Δ) (Or.inr rfl) (checkT_sound Γ Δ e₁ τ₁ h.1) (checkT_sound _ _ e₂ τ h.2)
  | Γ, Δ, .letOp .load as τ' e, τ, h => by
      simp only [checkT, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨rfl, hld⟩, hl⟩, he⟩ := h
      match as, hld, hl with
      | [.var n, a], hld, hl =>
          simp only [loadOk, Bool.and_eq_true, decide_eq_true_eq] at hld
          have hl' := checkL_sound Γ _ _ hl
          cases hl' with
          | cons _ hrest =>
            cases hrest with
            | cons ha _ => exact .load hld.1 hld.2 ha (checkT_sound _ _ e τ he)
  | Γ, Δ, .letOp (.m q) as τ' e, τ, h => by
      simp only [checkT, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨rfl, hl⟩, he⟩ := h
      exact .mop (checkL_sound Γ as _ hl) (checkT_sound _ _ e τ he)
  | Γ, Δ, .letOp .alloc _ _ _, τ, h => by simp [checkT] at h
  | Γ, Δ, .letOp .store _ _ _, τ, h => by simp [checkT] at h
  | Γ, Δ, .letOp .free _ _ _, τ, h => by simp [checkT] at h
  | Γ, Δ, .app a₁ a₂, τ, h => by
      simp only [checkT] at h
      split at h
      next τ₁ τ₂ _ =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨rfl, h₁⟩, h₂⟩ := h
        exact .app trivial (checkA_sound Γ a₁ _ h₁) (checkA_sound Γ a₂ τ₁ h₂)
      next => simp at h
  | Γ, Δ, .ite a e₁ e₂, τ, h => by
      simp only [checkT, Bool.and_eq_true] at h
      exact .ite (checkA_sound Γ a _ h.1.1) (checkT_sound Γ Δ e₁ τ h.1.2) (checkT_sound Γ Δ e₂ τ h.2)
  | Γ, Δ, .case _ _ _, τ, h => by simp [checkT] at h
end

/-! ## The instance: crc32_z's cap-var term, typed -/

/-- Γ₀ (T's `--cap-var` header): `[CAP_crc_table, CAP_buf]`, both caps. -/
def Γc : Ctx S₂ := [tcap, tcap]

/-- The term's own argument tuple: the atom the fix is applied to, under the two `ofInt .w64` binds. -/
def cvArg : Atom₂ :=
  match CVS.eCv 0 0 with
  | .letOp _ _ _ (.letOp _ _ _ (.app _ x)) => x
  | _ => .const .unit

/-- The fix's argument type: `inferA` of that tuple. Its result type is `bits 64` (RefuteCrc32Cv's `zrunCv` ends `doneB64`). -/
def cvTa : Ty₂ := (inferA (.base (.bits .w64) :: .base (.bits .w64) :: Γc) cvArg).getD tunit
def cvTr : Ty₂ := .base (.bits .w64)

def eTy (crc len : Int) : Tm₂ := retypeT (cvTa, cvTr) Γc (CVS.eCv crc len)

set_option maxRecDepth 200000 in
/-- TY1: the typed lift still lands on T's term (`lowerT` erases every annotation). -/
theorem lift_ty (crc len : Int) : lowerT (eTy crc len) = tl_crc32_cv crc len := rfl

set_option maxRecDepth 200000 in
/-- TY3: the derivation, for every crc and len. -/
theorem cv_typedB (crc len : Int) : HasTypeB Γc [true, true] (eTy crc len) cvTr :=
  checkT_sound _ _ _ _ (by rfl)

set_option maxRecDepth 200000 in
/-- TY4 (a): the `tunit`-annotated lift fails the checker. -/
theorem ctl_untyped : checkT Γc [true, true] (CVS.eCv 0 0) cvTr = false := by rfl

set_option maxRecDepth 200000 in
/-- TY4 (b): the result type is constrained. -/
theorem ctl_tint : checkT Γc [true, true] (eTy 0 0) tint = false := by rfl

set_option maxRecDepth 200000 in
/-- TY5: TypingB tracks no ownership through a tuple: Γ₀'s mask is never read. -/
theorem own_untracked : checkT Γc [false, false] (eTy 0 0) cvTr = true := by rfl

set_option maxRecDepth 200000 in
/-- TY6: C2's statics on the typed term. -/
theorem cv_wfB (crc len : Int) : Tm.wfB 2 (eTy crc len) = true := rfl

set_option maxRecDepth 200000 in
theorem cv_fnOk (crc len : Int) : Tm.fnOk (eTy crc len) = true := rfl

end Brownfield.S2BT

#print axioms Brownfield.S2BT.checkT_sound
#print axioms Brownfield.S2BT.lift_ty
#print axioms Brownfield.S2BT.cv_typedB
#print axioms Brownfield.S2BT.ctl_untyped
#print axioms Brownfield.S2BT.ctl_tint
#print axioms Brownfield.S2BT.own_untracked
#print axioms Brownfield.S2BT.cv_wfB
#print axioms Brownfield.S2BT.cv_fnOk
