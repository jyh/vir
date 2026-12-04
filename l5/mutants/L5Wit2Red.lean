/- Row 672 (O95, L5): the RED control for probes/L5Wit2.lean. The same program and typing proof, with ONE change: the second
   free after the k = 2 call is applied to x (the int, index 3 there) instead of the second capability handed back (index 2).
   Expected: exactly ONE error, in `Kc2_typed`, at one of the two `rfl`s of its second `.free` (index 3 is neither a cap in Γ
   nor live in Δ). -/
import VIRL5

namespace VIRL5.W672R
open VIRL1 VIRL2 VIRL5

/-- G2: borrows TWO capabilities and hands both back. -/
def G2 : Atom₅ := .lam t5int 2 (.retK (.var 2) [.var 0, .var 1])

/-- The continuation after the call: free both handed-back capabilities, return the int. -/
def Kc2 : Tm₅ := .letOp .free [.var 0] t5unit (.letOp .free [.var 3] t5unit (.ret (.var 4)))

/-- P2: `let c₁ ← alloc(1) in let c₂ ← alloc(1) in let x, c₁′, c₂′ ⇐ G2 5 [c₂ c₁] in free · free · ret x`. -/
def P2 : Tm₅ :=
  .letOp .alloc [.const (.int 1)] t5cap <|
  .letOp .alloc [.const (.int 1)] t5cap <|
  .letK t5int 2 (.appK G2 (.const (.int 5)) [.var 0, .var 1]) Kc2

theorem G2_typed : HasTypeA₅ [t5cap, t5cap] G2 (.arr t5int 2 t5int) := by
  refine .lam (Δ₀ := [false, false, false]) rfl rfl (fun n => by rcases n with _ | _ | _ | n <;> simp) rfl ?_
  exact .retK (ns := [0, 1]) rfl (.var rfl rfl)
    ⟨by simp, by simp [t5cap], fun n => by rcases n with _ | _ | _ | _ | _ | _ | n <;> simp⟩

theorem Kc2_typed : HasType₅ [t5cap, t5cap, t5int, t5cap, t5cap] [true, true, false, false, false] Kc2 t5int 0 := by
  refine .free rfl rfl ?_
  refine .free rfl rfl ?_
  exact .ret (fun n => by rcases n with _ | _ | _ | _ | _ | _ | _ | n <;> simp) (.var rfl rfl)

/-- **P2 is ⊢₅-typed, closed**, its lending call of TWO capabilities typed by `letK` over `appK` at k = 2. -/
theorem P2_typed : HasType₅ [] [] P2 t5int 0 := by
  refine .alloc .int ?_
  refine .alloc .int ?_
  refine .letK (Δ₁ := [true, true]) (Δ₂ := [false, false]) (.left (.left .nil)) rfl ?_ Kc2_typed
  exact .appK (ns := [0, 1]) G2_typed .int
    ⟨by simp, by simp [t5cap], fun n => by rcases n with _ | _ | n <;> simp⟩

end VIRL5.W672R
