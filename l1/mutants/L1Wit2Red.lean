/- Row 672 (O95, L1): the RED control for probes/L1Wit2.lean. den_typed asked to type EA's λ value at bool → int (EA is
   typed at int → int). Expected: exactly ONE error, in `red_den_typed_arrow`. -/
import VIRL1

namespace VIRL1.W672R
open VIRL1 VIRL1.L1

def EA : Tm₁ := .letE (.arr tint tint) (.ret (.lam tint (.ret (pr .add [.var 0, ci 1])))) (.ret (.var 0))
def lamA : Atom S₁ := .lam tint (.ret (pr .add [.var 0, ci 1]))

theorem EA_typed : HasType E₁ [] EA (.arr tint tint) := by unfold EA; typecheck

theorem EA_meaning : (∃ a, Steps EA (.ret a) ∧ a.eval = some lamA) ∧ den EA = Part.some lamA :=
  trace_den (n := 5) ⟨_, rfl, rfl⟩

theorem red_den_typed_arrow : lamA.IsValue ∧ HasTypeA E₁ [] lamA (.arr tbool tint) := by
  have hm : lamA ∈ den EA := by rw [EA_meaning.2]; exact Part.mem_some _
  exact den_typed lawful EA_typed hm

end VIRL1.W672R
