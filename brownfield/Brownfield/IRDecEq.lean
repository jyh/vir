/-
  STATUS-vir row 842 (PREDICTIONS-DN-H §0): decidable equality of IR states, so the kernel can decide that an IR run is back
  where it was (`cyc_eq`, a periodic run). No compiler or L2 file is edited.
  The IR's `Opd`/`Code` are mutual AND nested (`List Opd`), which the DecidableEq deriving handler refuses (bf-944: "None of
  the deriving handlers … applied to `Opd` and `Code`"; the toolchain's DecEq.lean: "nested inductive types are not supported
  yet"). So: a Bool equality by STRUCTURAL recursion (so the kernel reduces it), its soundness and reflexivity, and the
  instance from them. `Val` and `St` then derive theirs; L2's `Store` holds two Finmaps, whose instance is mathlib's.
-/
import VIRC.IR

namespace Brownfield.IREq
open VIRC VIRL2

mutual
/-- Structural Bool equality of operands. -/
def opdB (a b : Opd) : Bool :=
  match a, b with
  | .var n, .var m => n == m
  | .const c, .const d => decide (c = d)
  | .prim p os, .prim q ps => decide (p = q) && opdsB os ps
  | .code f c, .code g d => f == g && codeB c d
  | .pair x y, .pair c d => opdB x c && opdB y d
  | .fst x, .fst c => opdB x c
  | .snd x, .snd c => opdB x c
  | .inl x, .inl c => opdB x c
  | .inr x, .inr c => opdB x c
  | _, _ => false
termination_by structural a

def opdsB (as bs : List Opd) : Bool :=
  match as, bs with
  | [], [] => true
  | a :: as, b :: bs => opdB a b && opdsB as bs
  | _, _ => false
termination_by structural as

/-- Structural Bool equality of code. -/
def codeB (a b : Code) : Bool :=
  match a, b with
  | .ret o, .ret p => opdB o p
  | .letE c₁ c₂, .letE d₁ d₂ => codeB c₁ d₁ && codeB c₂ d₂
  | .letOp op os k, .letOp oq ps l => decide (op = oq) && opdsB os ps && codeB k l
  | .app f x, .app g y => opdB f g && opdB x y
  | .ite o c₁ c₂, .ite p d₁ d₂ => opdB o p && codeB c₁ d₁ && codeB c₂ d₂
  | .case o c₁ c₂, .case p d₁ d₂ => opdB o p && codeB c₁ d₁ && codeB c₂ d₂
  | _, _ => false
termination_by structural a
end

mutual
theorem opdB_sound (a b : Opd) (h : opdB a b = true) : a = b :=
  match a with
  | .var n => by
      cases b <;> simp [opdB] at h
      exact congrArg Opd.var h
  | .const c => by
      cases b <;> simp [opdB] at h
      exact congrArg Opd.const h
  | .prim p os => by
      cases b <;> simp [opdB] at h
      obtain ⟨rfl, h2⟩ := h
      exact congrArg (Opd.prim p) (opdsB_sound os _ h2)
  | .code f c => by
      cases b <;> simp [opdB] at h
      obtain ⟨rfl, h2⟩ := h
      exact congrArg (Opd.code f) (codeB_sound c _ h2)
  | .pair x y => by
      cases b <;> simp [opdB] at h
      exact congrArg₂ Opd.pair (opdB_sound x _ h.1) (opdB_sound y _ h.2)
  | .fst x => by
      cases b <;> simp [opdB] at h
      exact congrArg Opd.fst (opdB_sound x _ h)
  | .snd x => by
      cases b <;> simp [opdB] at h
      exact congrArg Opd.snd (opdB_sound x _ h)
  | .inl x => by
      cases b <;> simp [opdB] at h
      exact congrArg Opd.inl (opdB_sound x _ h)
  | .inr x => by
      cases b <;> simp [opdB] at h
      exact congrArg Opd.inr (opdB_sound x _ h)
termination_by structural a

theorem opdsB_sound (as bs : List Opd) (h : opdsB as bs = true) : as = bs :=
  match as with
  | [] => by cases bs <;> simp [opdsB] at h ⊢
  | a :: as => by
      cases bs <;> simp [opdsB] at h
      exact congrArg₂ List.cons (opdB_sound a _ h.1) (opdsB_sound as _ h.2)
termination_by structural as

theorem codeB_sound (a b : Code) (h : codeB a b = true) : a = b :=
  match a with
  | .ret o => by
      cases b <;> simp [codeB] at h
      exact congrArg Code.ret (opdB_sound o _ h)
  | .letE c₁ c₂ => by
      cases b <;> simp [codeB] at h
      exact congrArg₂ Code.letE (codeB_sound c₁ _ h.1) (codeB_sound c₂ _ h.2)
  | .letOp op os k => by
      cases b <;> simp [codeB] at h
      rename_i oq ps l
      have h1 : op = oq := by simp [h]
      have h2 : opdsB os ps = true := by simp [h]
      have h3 : codeB k l = true := by simp [h]
      rw [h1, opdsB_sound os _ h2, codeB_sound k _ h3]
  | .app f x => by
      cases b <;> simp [codeB] at h
      exact congrArg₂ Code.app (opdB_sound f _ h.1) (opdB_sound x _ h.2)
  | .ite o c₁ c₂ => by
      cases b <;> simp [codeB] at h
      rename_i p d₁ d₂
      have h1 : opdB o p = true := by simp [h]
      have h2 : codeB c₁ d₁ = true := by simp [h]
      have h3 : codeB c₂ d₂ = true := by simp [h]
      rw [opdB_sound o _ h1, codeB_sound c₁ _ h2, codeB_sound c₂ _ h3]
  | .case o c₁ c₂ => by
      cases b <;> simp [codeB] at h
      rename_i p d₁ d₂
      have h1 : opdB o p = true := by simp [h]
      have h2 : codeB c₁ d₁ = true := by simp [h]
      have h3 : codeB c₂ d₂ = true := by simp [h]
      rw [opdB_sound o _ h1, codeB_sound c₁ _ h2, codeB_sound c₂ _ h3]
termination_by structural a
end

mutual
theorem opdB_refl (a : Opd) : opdB a a = true :=
  match a with
  | .var _ => by simp [opdB]
  | .const _ => by simp [opdB]
  | .prim _ os => by simp [opdB, opdsB_refl os]
  | .code _ c => by simp [opdB, codeB_refl c]
  | .pair x y => by simp [opdB, opdB_refl x, opdB_refl y]
  | .fst x => by simp [opdB, opdB_refl x]
  | .snd x => by simp [opdB, opdB_refl x]
  | .inl x => by simp [opdB, opdB_refl x]
  | .inr x => by simp [opdB, opdB_refl x]
termination_by structural a

theorem opdsB_refl (as : List Opd) : opdsB as as = true :=
  match as with
  | [] => by simp [opdsB]
  | a :: as => by simp [opdsB, opdB_refl a, opdsB_refl as]
termination_by structural as

theorem codeB_refl (a : Code) : codeB a a = true :=
  match a with
  | .ret o => by simp [codeB, opdB_refl o]
  | .letE c₁ c₂ => by simp [codeB, codeB_refl c₁, codeB_refl c₂]
  | .letOp _ os k => by simp [codeB, opdsB_refl os, codeB_refl k]
  | .app f x => by simp [codeB, opdB_refl f, opdB_refl x]
  | .ite o c₁ c₂ => by simp [codeB, opdB_refl o, codeB_refl c₁, codeB_refl c₂]
  | .case o c₁ c₂ => by simp [codeB, opdB_refl o, codeB_refl c₁, codeB_refl c₂]
termination_by structural a
end

instance instDecEqOpd : DecidableEq VIRC.Opd := fun a b =>
  decidable_of_iff (opdB a b = true) ⟨opdB_sound a b, fun h => by subst h; exact opdB_refl a⟩

instance instDecEqCode : DecidableEq VIRC.Code := fun a b =>
  decidable_of_iff (codeB a b = true) ⟨codeB_sound a b, fun h => by subst h; exact codeB_refl a⟩

deriving instance DecidableEq for VIRC.Val
deriving instance DecidableEq for VIRC.St
deriving instance DecidableEq for VIRL2.Store

end Brownfield.IREq
