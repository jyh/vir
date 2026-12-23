/-
  STATUS-vir row 515 (PREDICTIONS-KM3-T): K-M3's coverage of T's output on the Lean arm (O111 plan item 3). `compile_x86` (s3)
  takes an L2 term with four source-side premises: ⊢₂ (`hty`), `Tm.wfB`, `Tm.fnOk` and `Tm.ok2`.
  - K3a: S2's test `Fragment2.ok` rejects the plants' lifted layer terms (`ok2` refuses alloc and free) and accepts the probes'.
  - K3b, `typedT_cha`: the lowering of a ⊢₂-typed term has no `app` whose head operand is a constant (`constHeadApp`).
  - K3c: every T layer term has one (its dispatcher's default `app (int 0) (int 0)`), for every argument, by `rfl`.
  - K3d: so no lift of any T layer term (any e whose `lowerT e` is T's term, whatever its annotations) is ⊢₂-typable, and `hty`
    cannot be met.
  The red came first: the same theorem over a head-blind mutant of the predicate fails in its `app` case alone
  (attempts/KM3Mut.lean, bf-049).
-/
import Brownfield.TLLift
import VIRC.Fragment2

namespace Brownfield
open VIRC VIRL1 VIRL2

/-- An operand that is a constant. -/
def isConstO : Opd → Bool
  | .const _ => true
  | _ => false

mutual
/-- Some `app` with a constant head operand occurs in this operand (inside a code value, at any depth). -/
def constHeadAppO : Opd → Bool
  | .var _ => false
  | .const _ => false
  | .prim _ os => constHeadAppL os
  | .code _ b => constHeadApp b
  | .pair o₁ o₂ => constHeadAppO o₁ || constHeadAppO o₂
  | .fst o => constHeadAppO o
  | .snd o => constHeadAppO o
  | .inl o => constHeadAppO o
  | .inr o => constHeadAppO o
def constHeadAppL : List Opd → Bool
  | [] => false
  | o :: os => constHeadAppO o || constHeadAppL os
/-- Some `app` in this code has a constant as its head operand. -/
def constHeadApp : Code → Bool
  | .ret o => constHeadAppO o
  | .letE c₁ c₂ => constHeadApp c₁ || constHeadApp c₂
  | .letOp _ os k => constHeadAppL os || constHeadApp k
  | .app f x => isConstO f || constHeadAppO f || constHeadAppO x
  | .ite o c₁ c₂ => constHeadAppO o || constHeadApp c₁ || constHeadApp c₂
  | .case o c₁ c₂ => constHeadAppO o || constHeadApp c₁ || constHeadApp c₂
end

/-- ⊢₂ types no constant as a function: every constant rule gives a base type. -/
theorem const_not_arr {Γ : Ctx S₂} {c : VIRL2.Const} {τ₁ τ₂ : Ty₂} (h : HasTypeA₂ Γ (.const c) (.arr τ₁ τ₂)) : False := by
  have key : ∀ τ, HasTypeA₂ Γ (.const c) τ → τ ≠ .arr τ₁ τ₂ := by
    intro τ hτ he
    cases hτ <;> simp [VIRL2.tint, VIRL2.tbool, VIRL2.tunit] at he
  exact key _ h rfl

theorem isConst_lowerA_typed {Γ : Ctx S₂} {a : Atom₂} {τ₁ τ₂ : Ty₂} (h : HasTypeA₂ Γ a (.arr τ₁ τ₂)) :
    isConstO (lowerA a) = false := by
  cases a <;> first | rfl | exact (const_not_arr h).elim

mutual
theorem typedA_cha : ∀ {Γ a τ}, HasTypeA₂ Γ a τ → constHeadAppO (lowerA a) = false
  | _, _, _, .var _ _ => rfl
  | _, _, _, .int => rfl
  | _, _, _, .bool => rfl
  | _, _, _, .unit => rfl
  | _, _, _, .bits => rfl
  | _, _, _, .prim h => by simp only [lowerA, constHeadAppO]; exact typedL_cha h
  | _, _, _, .lam _ _ _ _ h => by simp only [lowerA, constHeadAppO]; exact typedT_cha h
  | _, _, _, .fix _ _ _ _ h => by simp only [lowerA, constHeadAppO]; exact typedT_cha h
  | _, _, _, .pair h₁ h₂ => by simp [lowerA, constHeadAppO, typedA_cha h₁, typedA_cha h₂]
  | _, _, _, .fst h => by simp only [lowerA, constHeadAppO]; exact typedA_cha h
  | _, _, _, .snd h => by simp only [lowerA, constHeadAppO]; exact typedA_cha h
  | _, _, _, .inl _ h => by simp only [lowerA, constHeadAppO]; exact typedA_cha h
  | _, _, _, .inr _ h => by simp only [lowerA, constHeadAppO]; exact typedA_cha h
theorem typedL_cha : ∀ {Γ as τs}, HasTypeL₂ Γ as τs → constHeadAppL (lowerL as) = false
  | _, _, _, .nil => rfl
  | _, _, _, .cons h hs => by simp [lowerL, constHeadAppL, typedA_cha h, typedL_cha hs]
/-- K3b: the lowering of a ⊢₂-typed term has no `app` whose head operand is a constant. -/
theorem typedT_cha : ∀ {Γ Δ e τ}, HasType₂ Γ Δ e τ → constHeadApp (lowerT e) = false
  | _, _, _, _, .ret _ h => by simp only [lowerT, constHeadApp]; exact typedA_cha h
  | _, _, _, _, .retCap _ _ => rfl
  | _, _, _, _, .letE _ _ h₁ h₂ => by simp [lowerT, constHeadApp, typedT_cha h₁, typedT_cha h₂]
  | _, _, _, _, .alloc h he => by simp [lowerT, lowerL, constHeadApp, constHeadAppL, typedA_cha h, typedT_cha he]
  | _, _, _, _, .load _ _ h he => by
    simp [lowerT, lowerL, lowerA, constHeadApp, constHeadAppL, constHeadAppO, typedA_cha h, typedT_cha he]
  | _, _, _, _, .store _ _ h₁ h₂ he => by
    simp [lowerT, lowerL, lowerA, constHeadApp, constHeadAppL, constHeadAppO, typedA_cha h₁, typedA_cha h₂, typedT_cha he]
  | _, _, _, _, .free _ _ he => by
    simp [lowerT, lowerL, lowerA, constHeadApp, constHeadAppL, constHeadAppO, typedT_cha he]
  | _, _, _, _, .mop h he => by simp [lowerT, constHeadApp, typedL_cha h, typedT_cha he]
  | _, _, _, _, .app _ h₁ h₂ => by
    simp [lowerT, constHeadApp, isConst_lowerA_typed h₁, typedA_cha h₁, typedA_cha h₂]
  | _, _, _, _, .ite h h₁ h₂ => by simp [lowerT, constHeadApp, typedA_cha h, typedT_cha h₁, typedT_cha h₂]
  | _, _, _, _, .case h h₁ h₂ => by simp [lowerT, constHeadApp, typedA_cha h, typedT_cha h₁, typedT_cha h₂]
end

/-- The positive control: a ⊢₂-typed `app` whose head is a λ, and the predicate does not flag it. -/
theorem typed_app_control :
    HasType₂ ([] : Ctx S₂) [] (.app (.lam VIRL2.tint (.ret (.var 0))) (.const (.int 1))) VIRL2.tint :=
  .app (fun n => by simp) (.lam (Δ := [false]) (by decide) (by decide) (fun n => by cases n <;> simp) rfl
    (.ret (fun n => by cases n <;> simp) (.var rfl (by decide)))) .int

theorem control_cha : constHeadApp (lowerT (.app (.lam VIRL2.tint (.ret (.var 0))) (.const (.int 1)) : Tm₂)) = false := rfl

/-- If T's code has a constant-headed app, then no L2 term that lowers to it is ⊢₂-typable. -/
theorem untyped_of_cha {t : Code} (ht : constHeadApp t = true) {e : Tm₂} (he : lowerT e = t)
    {Γ : Ctx S₂} {Δ : List Bool} {τ : Ty₂} : ¬ HasType₂ Γ Δ e τ := by
  intro h
  have h0 := typedT_cha h
  rw [he, ht] at h0
  exact absurd h0 (by decide)

/-! K3c: each T layer term carries a constant-headed app, for every argument. -/
theorem cha_sum_copy (p n : Int) : constHeadApp (tl_sum_copy p n) = true := rfl
theorem cha_plant_R1 (p n : Int) : constHeadApp (tl_plant_R1 p n) = true := rfl
theorem cha_plant_R2 (p n : Int) : constHeadApp (tl_plant_R2 p n) = true := rfl
theorem cha_u32_add (a : Int) : constHeadApp (tl_u32_add a) = true := rfl
theorem cha_trunc8 (a : Int) : constHeadApp (tl_trunc8 a) = true := rfl
theorem cha_shl32 (a k : Int) : constHeadApp (tl_shl32 a k) = true := rfl
theorem cha_udiv32 (a b : Int) : constHeadApp (tl_udiv32 a b) = true := rfl
theorem cha_and64 (a b : Int) : constHeadApp (tl_and64 a b) = true := rfl
theorem cha_bool_logic (x y : Int) : constHeadApp (tl_bool_logic x y) = true := rfl

/-! K3d: no lift of any T layer term is ⊢₂-typable, whatever its annotations. -/
theorem km3_sum_copy (p n : Int) {e : Tm₂} (he : lowerT e = tl_sum_copy p n) {Γ Δ τ} : ¬ HasType₂ Γ Δ e τ :=
  untyped_of_cha (cha_sum_copy p n) he
theorem km3_plant_R1 (p n : Int) {e : Tm₂} (he : lowerT e = tl_plant_R1 p n) {Γ Δ τ} : ¬ HasType₂ Γ Δ e τ :=
  untyped_of_cha (cha_plant_R1 p n) he
theorem km3_plant_R2 (p n : Int) {e : Tm₂} (he : lowerT e = tl_plant_R2 p n) {Γ Δ τ} : ¬ HasType₂ Γ Δ e τ :=
  untyped_of_cha (cha_plant_R2 p n) he
theorem km3_u32_add (a : Int) {e : Tm₂} (he : lowerT e = tl_u32_add a) {Γ Δ τ} : ¬ HasType₂ Γ Δ e τ :=
  untyped_of_cha (cha_u32_add a) he
theorem km3_trunc8 (a : Int) {e : Tm₂} (he : lowerT e = tl_trunc8 a) {Γ Δ τ} : ¬ HasType₂ Γ Δ e τ :=
  untyped_of_cha (cha_trunc8 a) he
theorem km3_shl32 (a k : Int) {e : Tm₂} (he : lowerT e = tl_shl32 a k) {Γ Δ τ} : ¬ HasType₂ Γ Δ e τ :=
  untyped_of_cha (cha_shl32 a k) he
theorem km3_udiv32 (a b : Int) {e : Tm₂} (he : lowerT e = tl_udiv32 a b) {Γ Δ τ} : ¬ HasType₂ Γ Δ e τ :=
  untyped_of_cha (cha_udiv32 a b) he
theorem km3_and64 (a b : Int) {e : Tm₂} (he : lowerT e = tl_and64 a b) {Γ Δ τ} : ¬ HasType₂ Γ Δ e τ :=
  untyped_of_cha (cha_and64 a b) he
theorem km3_bool_logic (x y : Int) {e : Tm₂} (he : lowerT e = tl_bool_logic x y) {Γ Δ τ} : ¬ HasType₂ Γ Δ e τ :=
  untyped_of_cha (cha_bool_logic x y) he

/-- The lift `raiseT` is one such e: so `compile_x86`'s `hty` fails for T's lifted probe, for every argument. -/
theorem km3_raise_u32_add (a : Int) {Γ Δ τ} : ¬ HasType₂ Γ Δ (raiseT (tl_u32_add a)) τ :=
  km3_u32_add a (tl_lift_u32_add a)

/-! K3a: S2's test, at concrete arguments. The plants are REJECTED (`ok2` refuses alloc and free); the probes are ACCEPTED. -/
theorem s2_rejects_sum_copy : Fragment2.ok (raiseT (tl_sum_copy 0 16)) = false := by decide
theorem s2_rejects_plant_R1 : Fragment2.ok (raiseT (tl_plant_R1 0 16)) = false := by decide
theorem s2_rejects_plant_R2 : Fragment2.ok (raiseT (tl_plant_R2 0 17)) = false := by decide
theorem s2_accepts_u32_add : Fragment2.ok (raiseT (tl_u32_add 5)) = true := by decide
theorem s2_accepts_trunc8 : Fragment2.ok (raiseT (tl_trunc8 300)) = true := by decide
theorem s2_accepts_shl32 : Fragment2.ok (raiseT (tl_shl32 5 3)) = true := by decide
theorem s2_accepts_udiv32 : Fragment2.ok (raiseT (tl_udiv32 100 7)) = true := by decide
theorem s2_accepts_and64 : Fragment2.ok (raiseT (tl_and64 12 10)) = true := by decide
theorem s2_accepts_bool_logic : Fragment2.ok (raiseT (tl_bool_logic 1 0)) = true := by decide

end Brownfield

#print axioms Brownfield.typedT_cha
#print axioms Brownfield.typed_app_control
#print axioms Brownfield.control_cha
#print axioms Brownfield.untyped_of_cha
#print axioms Brownfield.cha_sum_copy
#print axioms Brownfield.cha_bool_logic
#print axioms Brownfield.km3_sum_copy
#print axioms Brownfield.km3_plant_R1
#print axioms Brownfield.km3_plant_R2
#print axioms Brownfield.km3_u32_add
#print axioms Brownfield.km3_trunc8
#print axioms Brownfield.km3_shl32
#print axioms Brownfield.km3_udiv32
#print axioms Brownfield.km3_and64
#print axioms Brownfield.km3_bool_logic
#print axioms Brownfield.km3_raise_u32_add
#print axioms Brownfield.s2_rejects_sum_copy
#print axioms Brownfield.s2_rejects_plant_R1
#print axioms Brownfield.s2_rejects_plant_R2
#print axioms Brownfield.s2_accepts_u32_add
#print axioms Brownfield.s2_accepts_trunc8
#print axioms Brownfield.s2_accepts_shl32
#print axioms Brownfield.s2_accepts_udiv32
#print axioms Brownfield.s2_accepts_and64
#print axioms Brownfield.s2_accepts_bool_logic
