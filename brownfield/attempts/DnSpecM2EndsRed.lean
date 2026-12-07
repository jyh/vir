/-
  STATUS-vir row 864, the RED: `walkM2_ends` with its bound's + 1 removed (src + 2·max(cap, 0)), proved by the same script.
  It must fail at the one step that uses the bound, the last `omega` (src + 2·max(cap, 0) < src + 2·max(cap, 0) is false).
  Brownfield/DnSpecM2Ends.lean's T10 example shows the mutant statement is FALSE there, not merely unproved.
-/
import Brownfield.DnSpecM2Ends

namespace Brownfield.DNS

theorem walkM2_ends_mutant (msg : List Int) (en src space : Int) (hs : 0 ≤ src) :
    (dnSpecM2 msg en src space (src + 2 * max (if space > 256 then 256 else space) 0).toNat).isSome = true := by
  unfold dnSpecM2
  generalize (if space > 256 then 256 else space) = c
  by_cases h0 : src = en ∨ msg.getD src.toNat 0 = 0
  · rw [if_pos h0]
    rfl
  · rw [if_neg h0]
    have h1 := le_max_left c 0
    have h2 := le_max_right c 0
    refine walkM2_isSome msg en src c _ src [] (-1) (max c 0) hs h2 ?_ ?_
    · simp only [List.length_nil, Nat.cast_zero, sub_zero]
      exact h1
    · rw [Int.toNat_of_nonneg (by omega)]
      omega

end Brownfield.DNS
