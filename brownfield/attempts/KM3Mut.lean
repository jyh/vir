/- STATUS-vir row 515, RED FIRST (PREDICTIONS-KM3-T K3e). Not part of the library. This is KM3.lean's general theorem with the
   predicate made HEAD-BLIND: the mutant flags EVERY `app`, not only one whose head operand is a constant. Declared in this header
   BEFORE its build (bf-049):
   - The red: EXACTLY ONE error, in `typedT_chaM`'s `app` case, because a typed `app` need not be constant-headed.
   - The controls hold in the same file. `typed_app_controlM` is a ⊢₂ derivation of an app whose head is a λ.
     `control_flaggedM` (by `rfl`) shows that the mutant flags that app, so the mutant's general claim is false. The red is
     therefore for the right reason. -/
import Brownfield.TLLift
import VIRC.Fragment2

namespace Brownfield
open VIRC VIRL1 VIRL2

mutual
def chaMO : Opd → Bool
  | .var _ => false
  | .const _ => false
  | .prim _ os => chaML os
  | .code _ b => chaM b
  | .pair o₁ o₂ => chaMO o₁ || chaMO o₂
  | .fst o => chaMO o
  | .snd o => chaMO o
  | .inl o => chaMO o
  | .inr o => chaMO o
def chaML : List Opd → Bool
  | [] => false
  | o :: os => chaMO o || chaML os
/-- MUTANT: every `app` is flagged (the head test is replaced by `true`). -/
def chaM : Code → Bool
  | .ret o => chaMO o
  | .letE c₁ c₂ => chaM c₁ || chaM c₂
  | .letOp _ os k => chaML os || chaM k
  | .app f x => true || chaMO f || chaMO x
  | .ite o c₁ c₂ => chaMO o || chaM c₁ || chaM c₂
  | .case o c₁ c₂ => chaMO o || chaM c₁ || chaM c₂
end

mutual
theorem typedA_chaM : ∀ {Γ a τ}, HasTypeA₂ Γ a τ → chaMO (lowerA a) = false
  | _, _, _, .var _ _ => rfl
  | _, _, _, .int => rfl
  | _, _, _, .bool => rfl
  | _, _, _, .unit => rfl
  | _, _, _, .bits => rfl
  | _, _, _, .prim h => by simp only [lowerA, chaMO]; exact typedL_chaM h
  | _, _, _, .lam _ _ _ _ h => by simp only [lowerA, chaMO]; exact typedT_chaM h
  | _, _, _, .fix _ _ _ _ h => by simp only [lowerA, chaMO]; exact typedT_chaM h
  | _, _, _, .pair h₁ h₂ => by simp [lowerA, chaMO, typedA_chaM h₁, typedA_chaM h₂]
  | _, _, _, .fst h => by simp only [lowerA, chaMO]; exact typedA_chaM h
  | _, _, _, .snd h => by simp only [lowerA, chaMO]; exact typedA_chaM h
  | _, _, _, .inl _ h => by simp only [lowerA, chaMO]; exact typedA_chaM h
  | _, _, _, .inr _ h => by simp only [lowerA, chaMO]; exact typedA_chaM h
theorem typedL_chaM : ∀ {Γ as τs}, HasTypeL₂ Γ as τs → chaML (lowerL as) = false
  | _, _, _, .nil => rfl
  | _, _, _, .cons h hs => by simp [lowerL, chaML, typedA_chaM h, typedL_chaM hs]
theorem typedT_chaM : ∀ {Γ Δ e τ}, HasType₂ Γ Δ e τ → chaM (lowerT e) = false
  | _, _, _, _, .ret _ h => by simp only [lowerT, chaM]; exact typedA_chaM h
  | _, _, _, _, .retCap _ _ => rfl
  | _, _, _, _, .letE _ _ h₁ h₂ => by simp [lowerT, chaM, typedT_chaM h₁, typedT_chaM h₂]
  | _, _, _, _, .alloc h he => by simp [lowerT, lowerL, chaM, chaML, typedA_chaM h, typedT_chaM he]
  | _, _, _, _, .load _ _ h he => by
    simp [lowerT, lowerL, lowerA, chaM, chaML, chaMO, typedA_chaM h, typedT_chaM he]
  | _, _, _, _, .store _ _ h₁ h₂ he => by
    simp [lowerT, lowerL, lowerA, chaM, chaML, chaMO, typedA_chaM h₁, typedA_chaM h₂, typedT_chaM he]
  | _, _, _, _, .free _ _ he => by simp [lowerT, lowerL, lowerA, chaM, chaML, chaMO, typedT_chaM he]
  | _, _, _, _, .mop h he => by simp [lowerT, chaM, typedL_chaM h, typedT_chaM he]
  | _, _, _, _, .app _ h₁ h₂ => by simp [lowerT, chaM, typedA_chaM h₁, typedA_chaM h₂]
  | _, _, _, _, .ite h h₁ h₂ => by simp [lowerT, chaM, typedA_chaM h, typedT_chaM h₁, typedT_chaM h₂]
  | _, _, _, _, .case h h₁ h₂ => by simp [lowerT, chaM, typedA_chaM h, typedT_chaM h₁, typedT_chaM h₂]
end

/-- The control: a ⊢₂-typed `app` whose head is a λ. -/
theorem typed_app_controlM :
    HasType₂ ([] : Ctx S₂) [] (.app (.lam VIRL2.tint (.ret (.var 0))) (.const (.int 1))) VIRL2.tint :=
  .app (fun n => by simp) (.lam (Δ := [false]) (by decide) (by decide) (fun n => by cases n <;> simp) rfl
    (.ret (fun n => by cases n <;> simp) (.var rfl (by decide)))) .int

/-- The mutant flags that typed app, so its general claim is false. -/
theorem control_flaggedM : chaM (lowerT (.app (.lam VIRL2.tint (.ret (.var 0))) (.const (.int 1)) : Tm₂)) = true := rfl

end Brownfield

#print axioms Brownfield.typed_app_controlM
#print axioms Brownfield.control_flaggedM
#print axioms Brownfield.typedT_chaM
