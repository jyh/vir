/- Row 672 (O95, L1): refuter D's UNRUN K2 sub-part, closed: `den_typed` at an ARROW type. The program binds a λ and returns it,
   so its denotation is a λ VALUE; den_typed's premises (S₁ lawful, the closed typing at int → int, membership in den) are all
   proved, and its conclusion lands on that value. -/
import VIRL1

namespace VIRL1.W672
open VIRL1 VIRL1.L1

/-- `let f:int→int = ret (λ(x:int). ret add(x,1)) in ret f` -/
def EA : Tm₁ := .letE (.arr tint tint) (.ret (.lam tint (.ret (pr .add [.var 0, ci 1])))) (.ret (.var 0))

/-- The λ value EA denotes. -/
def lamA : Atom S₁ := .lam tint (.ret (pr .add [.var 0, ci 1]))

theorem EA_typed : HasType E₁ [] EA (.arr tint tint) := by unfold EA; typecheck

theorem EA_meaning : (∃ a, Steps EA (.ret a) ∧ a.eval = some lamA) ∧ den EA = Part.some lamA :=
  trace_den (n := 5) ⟨_, rfl, rfl⟩

/-- **den_typed at an arrow type, closed:** the value in EA's denotation is a λ, and den_typed types it at int → int. -/
theorem w_den_typed_arrow : lamA ∈ den EA ∧ lamA.IsValue ∧ HasTypeA E₁ [] lamA (.arr tint tint) := by
  have hm : lamA ∈ den EA := by rw [EA_meaning.2]; exact Part.mem_some _
  exact ⟨hm, den_typed lawful EA_typed hm⟩

end VIRL1.W672

#print axioms VIRL1.W672.EA_typed
#print axioms VIRL1.W672.w_den_typed_arrow
