/-
  STATUS-vir row 801 stage S12 (PREDICTIONS-CARES-WHOLE-X86-S12; HAND-WRITTEN, generic: names no program). Lemmas that let a
  stage-1/2 fact about a LARGE term be proved without the elaborator evaluating the term (bf-790: the template's elaborator-level
  `rfl` on the whole of c-ares, 323,692 B of term, did not finish its first declaration in 14 min):
  - ERASURE: `lowerT (retypeT fx Γ e) = lowerT e` (re-annotation changes only annotations, which lowerT erases) and
    `lowerT (raiseT c) = c` (lifting then lowering is the identity), each by structural induction with its Atom and List twins;
  - PEELS: one `ofInt` letOp of an integer constant, taken off the front of a term, for TypedS's checker, `Tm.wfB`, `Tm.fnOk`,
    `Tm.ok2` and the table `lower2T` builds. Each is definitional (`rfl`), by `cases` on the width where a decision reads it.
  A parameterised term whose parameters sit only in such letOps then reduces, by peels, to a CLOSED core, whose facts the kernel
  decides (`decide +kernel`).
-/
import Brownfield.S2B.TypedS
import Brownfield.Lift
import VIRC.Lower
import VIRC.Fragment
import VIRC.Fragment2
import VIRC.Lower2

namespace Brownfield.S2BL
open VIRC VIRL1 VIRL2 Brownfield.S2BT

mutual
theorem lowerA_retypeA (fx : Ty₂ × Ty₂) : ∀ (Γ : Ctx S₂) (a : Atom₂), lowerA (retypeA fx Γ a) = lowerA a
  | _, .var _ => rfl
  | _, .const _ => rfl
  | Γ, .prim _ as => by simp only [retypeA, lowerA, lowerL_retypeL fx Γ as]
  | _, .lam τ e => by simp only [retypeA, lowerA, lowerT_retypeT fx _ e]
  | _, .fix _ _ e => by simp only [retypeA, lowerA, lowerT_retypeT fx _ e]
  | Γ, .pair a b => by simp only [retypeA, lowerA, lowerA_retypeA fx Γ a, lowerA_retypeA fx Γ b]
  | Γ, .fst a => by simp only [retypeA, lowerA, lowerA_retypeA fx Γ a]
  | Γ, .snd a => by simp only [retypeA, lowerA, lowerA_retypeA fx Γ a]
  | Γ, .inl _ a => by simp only [retypeA, lowerA, lowerA_retypeA fx Γ a]
  | Γ, .inr _ a => by simp only [retypeA, lowerA, lowerA_retypeA fx Γ a]
theorem lowerL_retypeL (fx : Ty₂ × Ty₂) : ∀ (Γ : Ctx S₂) (as : List Atom₂), lowerL (retypeL fx Γ as) = lowerL as
  | _, [] => rfl
  | Γ, a :: as => by simp only [retypeL, lowerL, lowerA_retypeA fx Γ a, lowerL_retypeL fx Γ as]
theorem lowerT_retypeT (fx : Ty₂ × Ty₂) : ∀ (Γ : Ctx S₂) (e : Tm₂), lowerT (retypeT fx Γ e) = lowerT e
  | Γ, .ret a => by simp only [retypeT, lowerT, lowerA_retypeA fx Γ a]
  | Γ, .letE _ e₁ e₂ => by simp only [retypeT, lowerT, lowerT_retypeT fx Γ e₁, lowerT_retypeT fx _ e₂]
  | Γ, .letOp _ as _ e => by simp only [retypeT, lowerT, lowerL_retypeL fx Γ as, lowerT_retypeT fx _ e]
  | Γ, .app a b => by simp only [retypeT, lowerT, lowerA_retypeA fx Γ a, lowerA_retypeA fx Γ b]
  | Γ, .ite a e₁ e₂ => by simp only [retypeT, lowerT, lowerA_retypeA fx Γ a, lowerT_retypeT fx Γ e₁, lowerT_retypeT fx Γ e₂]
  | Γ, .case a e₁ e₂ => by simp only [retypeT, lowerT, lowerA_retypeA fx Γ a, lowerT_retypeT fx _ e₁, lowerT_retypeT fx _ e₂]
end

mutual
theorem lowerA_raiseA : ∀ o : Opd, lowerA (raiseA o) = o
  | .var _ => rfl
  | .const _ => rfl
  | .prim _ os => by simp only [raiseA, lowerA, lowerL_raiseL os]
  | .code false b => by simp only [raiseA, lowerA, lowerT_raiseT b]
  | .code true b => by simp only [raiseA, lowerA, lowerT_raiseT b]
  | .pair a b => by simp only [raiseA, lowerA, lowerA_raiseA a, lowerA_raiseA b]
  | .fst a => by simp only [raiseA, lowerA, lowerA_raiseA a]
  | .snd a => by simp only [raiseA, lowerA, lowerA_raiseA a]
  | .inl a => by simp only [raiseA, lowerA, lowerA_raiseA a]
  | .inr a => by simp only [raiseA, lowerA, lowerA_raiseA a]
theorem lowerL_raiseL : ∀ os : List Opd, lowerL (raiseL os) = os
  | [] => rfl
  | o :: os => by simp only [raiseL, lowerL, lowerA_raiseA o, lowerL_raiseL os]
theorem lowerT_raiseT : ∀ c : Code, lowerT (raiseT c) = c
  | .ret o => by simp only [raiseT, lowerT, lowerA_raiseA o]
  | .letE c₁ c₂ => by simp only [raiseT, lowerT, lowerT_raiseT c₁, lowerT_raiseT c₂]
  | .letOp _ os k => by simp only [raiseT, lowerT, lowerL_raiseL os, lowerT_raiseT k]
  | .app f x => by simp only [raiseT, lowerT, lowerA_raiseA f, lowerA_raiseA x]
  | .ite o c₁ c₂ => by simp only [raiseT, lowerT, lowerA_raiseA o, lowerT_raiseT c₁, lowerT_raiseT c₂]
  | .case o c₁ c₂ => by simp only [raiseT, lowerT, lowerA_raiseA o, lowerT_raiseT c₁, lowerT_raiseT c₂]
end

/-- Peel: TypedS's checker on an `ofInt` of an integer constant checks the rest under the bits binder. -/
theorem checkT_ofInt (Γ : Ctx S₂) (Δ : List Bool) (w : Width) (x : Int) (e : Tm₂) (τ : Ty₂) :
    S2BS.checkT Γ Δ (.letOp (.m (.ofInt w)) [.const (.int x)] (.base (.bits w)) e) τ =
      S2BS.checkT (.base (.bits w) :: Γ) (false :: Δ) e τ := by
  cases w <;> rfl

/-- Peel: `Tm.wfB` past a letOp of an integer constant. -/
theorem wfB_letOp_int (n : Nat) (o : Op) (x : Int) (τ : Ty₂) (e : Tm₂) :
    Tm.wfB n (.letOp o [.const (.int x)] τ e) = Tm.wfB (n + 1) e := rfl

/-- Peel: `Tm.fnOk` past a letOp of an integer constant. -/
theorem fnOk_letOp_int (o : Op) (x : Int) (τ : Ty₂) (e : Tm₂) :
    Tm.fnOk (.letOp o [.const (.int x)] τ e) = Tm.fnOk e := rfl

/-- Peel: `Tm.ok2` past a modular letOp of an integer constant: the constant's range, then the rest. -/
theorem ok2_letOp_int (q : MOp) (x : Int) (τ : Ty₂) (e : Tm₂) :
    Tm.ok2 (.letOp (.m q) [.const (.int x)] τ e) = ((inRange x && true) && Tm.ok2 e) := rfl

/-- Peel: the table `lower2T` builds past a letOp of an integer constant is the rest's, under the binder. -/
theorem lower2T_letOp_int_snd (Γ : Ctx S₂) (o : Op) (x : Int) (τ : Ty₂) (e : Tm₂) (t : Table) :
    (lower2T Γ (.letOp o [.const (.int x)] τ e) t).2 = (lower2T (τ :: Γ) e t).2 := rfl

end Brownfield.S2BL

#print axioms Brownfield.S2BL.lowerT_retypeT
#print axioms Brownfield.S2BL.lowerT_raiseT
#print axioms Brownfield.S2BL.checkT_ofInt
#print axioms Brownfield.S2BL.wfB_letOp_int
#print axioms Brownfield.S2BL.fnOk_letOp_int
#print axioms Brownfield.S2BL.ok2_letOp_int
#print axioms Brownfield.S2BL.lower2T_letOp_int_snd
