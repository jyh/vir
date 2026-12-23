/-
  STATUS-vir row 864 (DESIGN-MUSL-AGENT-FIX's choice M2; route step 2): M2's walk always ENDS, term-free. Written by hand.
  The measure is p + 2·r, r any bound on the room left (cap - out.length ≤ r, 0 ≤ r). A pointer that does not return moves p
  strictly back (M2's `j >= p-base` refuses the rest) and keeps r. A label that does not return moves p forward by b + 1 and
  spends b + 1 of the room, so p + 2·r falls by b + 1. Either way the measure falls by at least 1, and it starts at
  src + 2·max(cap, 0), so `dnBoundM2` = src + 2·max(cap, 0) + 1 iterations are enough. Its census is
  logs/cand861-musl-model-checks.out check B (0 of 200,616 cases past the bound).
  The bound cannot lose its + 1: at census case T10 (the name "a", src 0, space 0) one iteration less ends nothing.
-/
import Mathlib.Tactic.SplitIfs
import Brownfield.DnSpecM2

namespace Brownfield.DNS

/-- M2's walk returns within any fuel above the measure p + 2·r, for r a bound on the room left. -/
theorem walkM2_isSome (msg : List Int) (en src cap : Int) :
    ∀ (n : Nat) (p : Int) (out : List Int) (ln : Int) (r : Int), 0 ≤ p → 0 ≤ r →
      cap - (out.length : Int) ≤ r → p + 2 * r < (n : Int) →
      (walkM2 msg en src cap n p out ln).isSome = true := by
  intro n
  induction n with
  | zero =>
    intro p out ln r hp hr _ h
    omega
  | succ n ih =>
    intro p out ln r hp hr hroom h
    simp only [walkM2]
    split_ifs
    all_goals first
      | rfl
      | (refine ih _ _ _ r ?_ hr hroom ?_ <;> omega)
      | (refine ih _ _ _ (r - (((msg.getD p.toNat 0).toNat : Int) + 1)) ?_ ?_ ?_ ?_ <;>
          (try rw [List.length_append, List.length_append, List.length_map, List.length_range,
                   List.length_singleton]) <;> omega)

/-- **walkM2_ends**: under B1's 0 ≤ src, M2 returns at the fuel `dnBoundM2` = src + 2·max(cap, 0) + 1. -/
theorem walkM2_ends (msg : List Int) (en src space : Int) (hs : 0 ≤ src) :
    (dnSpecM2 msg en src space (dnBoundM2 src space)).isSome = true := by
  unfold dnSpecM2 dnBoundM2
  generalize (if space > 256 then 256 else space) = c
  by_cases h0 : src = en ∨ msg.getD src.toNat 0 = 0
  · rw [if_pos h0]
    rfl
  · rw [if_neg h0]
    have h1 := Int.le_max_left c 0
    have h2 := Int.le_max_right c 0
    refine walkM2_isSome msg en src c _ src [] (-1) (max c 0) hs h2 ?_ ?_
    · simp only [List.length_nil]
      omega
    · rw [Int.toNat_of_nonneg (by omega)]
      omega

/-- The bound is not one too generous: at census case T10 (the name "a", src 0, space 0, so dnBoundM2 = 1), M2 at
  dnBoundM2 - 1 iterations ends nothing. -/
example : dnSpecM2 [1, 97, 0] 3 0 0 (dnBoundM2 0 0 - 1) = none := by decide

/-- …and at dnBoundM2 it returns what the object returns natively there (RET -1, dest of 0 cells). -/
example : dnOutM2 [1, 97, 0] 3 0 0 (dnBoundM2 0 0) = some (-1, []) := by decide

end Brownfield.DNS

#print axioms Brownfield.DNS.walkM2_isSome
#print axioms Brownfield.DNS.walkM2_ends
