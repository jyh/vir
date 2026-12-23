/-
  BROWNFIELD spike, the lift (seat brief §1 + Addendum 1). `lowerT` erases only types, so un-lowering with ANY annotation is a right
  inverse of it. With no ⊢₂ step in the first subset (Addendum 1: ⊢₂ cannot type a loop over memory), the annotation is arbitrary;
  `tunit` is used everywhere. The kernel checks, for T's term of each spike file: `lowerT (raiseT t) = t` and `Fragment.ok (raiseT t)`.
-/
import Brownfield.T_sum_copy
import Brownfield.T_plant_R1
import Brownfield.T_plant_R2

namespace Brownfield
open VIRC VIRL1 VIRL2

mutual
def raiseA : Opd → Atom₂
  | .var n => .var n
  | .const c => .const c
  | .prim p os => .prim p (raiseL os)
  | .code false b => .lam tunit (raiseT b)
  | .code true b => .fix tunit tunit (raiseT b)
  | .pair a b => .pair (raiseA a) (raiseA b)
  | .fst a => .fst (raiseA a)
  | .snd a => .snd (raiseA a)
  | .inl a => .inl tunit (raiseA a)
  | .inr a => .inr tunit (raiseA a)
def raiseL : List Opd → List Atom₂
  | [] => []
  | o :: os => raiseA o :: raiseL os
def raiseT : Code → Tm₂
  | .ret o => .ret (raiseA o)
  | .letE c₁ c₂ => .letE tunit (raiseT c₁) (raiseT c₂)
  | .letOp op os k => .letOp op (raiseL os) tunit (raiseT k)
  | .app f x => .app (raiseA f) (raiseA x)
  | .ite o c₁ c₂ => .ite (raiseA o) (raiseT c₁) (raiseT c₂)
  | .case o c₁ c₂ => .case (raiseA o) (raiseT c₁) (raiseT c₂)
end

/-- The lifted L2 programs: the agent's `e`, which here carries no information beyond T's term. -/
def eSum (p n : Int) : Tm₂ := raiseT (t_sumcopy p n)
def eR1 (p n : Int) : Tm₂ := raiseT (t_plantR1 p n)
def eR2 (p n : Int) : Tm₂ := raiseT (t_plantR2 p n)

/-- BF2 (kernel, by definitional unfolding, for every argument): the lift lands exactly on T's term. -/
theorem lift_sum (p n : Int) : lowerT (eSum p n) = t_sumcopy p n := rfl
theorem lift_R1 (p n : Int) : lowerT (eR1 p n) = t_plantR1 p n := rfl
theorem lift_R2 (p n : Int) : lowerT (eR2 p n) = t_plantR2 p n := rfl

/-- C2's checked predicate accepts each lifted program, for every argument. -/
theorem frag_sum (p n : Int) : Fragment.ok (eSum p n) = true := rfl
theorem frag_R1 (p n : Int) : Fragment.ok (eR1 p n) = true := rfl
theorem frag_R2 (p n : Int) : Fragment.ok (eR2 p n) = true := rfl

/-- So stage S1 compiles each lifted program to exactly T's term. -/
theorem s1_sum (p n : Int) : compileS1 (eSum p n) = some (t_sumcopy p n) := by
  simp [compileS1, frag_sum, lift_sum]

end Brownfield

#print axioms Brownfield.lift_sum
#print axioms Brownfield.frag_sum
#print axioms Brownfield.s1_sum
