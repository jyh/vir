/- Row 671 (O95, L5): the RED control for probes/L5Wit.lean. The same program and the same typing proof, with ONE change: the
   free after the call is applied to x (the int, index 1) instead of c′ (the capability handed back, index 0). Index 1 is
   neither a cap in Γ nor live in Δ. Expected: exactly ONE error, at the SECOND `rfl` of `.free rfl rfl` (Δ[1]? is false),
   as the scratch build located it (the first expectation, written before that build, named the first `rfl`). -/
import VIRL5

namespace VIRL5.W671R
open VIRL1 VIRL2 VIRL5

def G : Atom₅ := .lam t5int 1 (.retK (.var 1) [.var 0])

def P1 : Tm₅ :=
  .letOp .alloc [.const (.int 1)] t5cap <|
  .letK t5int 1 (.appK G (.const (.int 5)) [.var 0]) <|
  .letOp .free [.var 1] t5unit <|
  .ret (.var 2)

theorem G_typed : HasTypeA₅ [t5cap] G (.arr t5int 1 t5int) := by
  refine .lam (Δ₀ := [false, false]) rfl rfl (fun n => by rcases n with _ | _ | n <;> simp) rfl ?_
  exact .retK (ns := [0]) rfl (.var rfl rfl)
    ⟨by simp, by simp [t5cap], fun n => by rcases n with _ | _ | _ | n <;> simp⟩

theorem red_P1_typed : HasType₅ [] [] P1 t5int 0 := by
  refine .alloc .int ?_
  refine .letK (Δ₁ := [true]) (Δ₂ := [false]) (.left .nil) rfl ?_ ?_
  · exact .appK (ns := [0]) G_typed .int ⟨by simp, by simp [t5cap], fun n => by rcases n with _ | n <;> simp⟩
  · refine .free rfl rfl ?_
    exact .ret (fun n => by rcases n with _ | _ | _ | _ | n <;> simp) (.var rfl rfl)

end VIRL5.W671R
