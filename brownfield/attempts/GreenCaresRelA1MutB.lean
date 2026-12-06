/-
  STATUS-vir row 762 stage 3 (PREDICTIONS-CARES-A1-REL): the relation for the AGENT-WRITTEN fix A1 (DESIGN-CARES-AGENT-FIX:
  `if (*name && *(p - 1) != '.')` → `if (*name)`), over the spec (no T term). A1's count reserves the last label's length byte for
  EVERY non-empty name, so the bytes the 1.11.0 writer writes are no more than A1's count for EVERY name, the bug's included:
  |(enc s).1| ≤ cntA1. Adapted by hand from GreenCaresRel's `rel_main`/`enc_le`/`cntK_eq` (row 709 S6d): `tl` (1 unless the list
  is empty or ends on '.') becomes `tlA` (1 unless the list is empty), and the off-bug hypothesis is gone, because its one use
  (deriving `tl = 1` in the last-label case) is now `tlA = 1` for any non-empty list. No source file is edited.
-/
import Brownfield.GreenCaresRel

namespace Brownfield.CRA1
open Brownfield.CS (lab encW enc lab_len)
open Brownfield.CK (lc)
open Brownfield.SU (bsR bsN byt)
open Brownfield.CR (lab_lc lab_rest cntL tl lastB)

/-- 1 unless the list is empty: A1's last length byte. -/
def tlA (s : List Nat) : Nat := if s ≠ [] ∧ lastB s ≠ some 46 then 1 else 0

/-- A1's count as a function of the bytes. -/
def cntA1L (s : List Nat) : Nat := 1 + lc s + tlA s

/-- A1's count of name's bytes before z (`cares_count_a1`'s value; row 762 stage 2 proves the patched term returns it). -/
def cntA1 (name : Int) (fn : Int → Int) (z : Int) : Nat := 1 + lc (bsR name fn z 0) + (if 0 < z then 1 else 0)

/-- (A1) for EVERY byte list, the writer's bytes are no more than A1's count (rel_main without its off-bug hypothesis). -/
theorem relA1_main : ∀ (n : Nat) (s : List Nat), s.length ≤ n → (encW s).1.length ≤ cntA1L s
  | _, [], _ => by simp [encW, cntA1L, tlA, lc]
  | 0, _ :: _, hn => by simp at hn
  | n + 1, b :: r, hn => by
    by_cases h46 : b = 46
    · simp [encW, h46]
    · by_cases h63 : 63 < (lab (b :: r)).1.length
      · simp [encW, h46, h63]
      · have hE : (encW (b :: r)).1 =
            (lab (b :: r)).1.length :: (lab (b :: r)).1 ++ (encW ((lab (b :: r)).2.drop 1)).1 := by
          simp only [encW, if_neg h46, if_neg h63]
        have hA := lab_lc (b :: r)
        have ht : tlA (b :: r) = 1 := by simp [tlA]
        rcases lab_rest (b :: r) with h0 | ⟨R, hR⟩
        · have hd : (lab (b :: r)).2.drop 1 = [] := by rw [h0]; rfl
          have h1 : (encW []).1 = [0] := by simp [encW]
          have hl0 : lc ([] : List Nat) = 0 := rfl
          rw [h0] at hA
          rw [hE, hd, h1]
          simp only [List.length_cons, List.length_append, List.length_nil]
          unfold cntA1L; rw [ht]
          omega
        · have hd : (lab (b :: r)).2.drop 1 = R := by rw [hR]; rfl
          have hlen := lab_len (b :: r)
          rw [hR] at hlen
          simp only [List.length_cons] at hlen hn
          have ih := relA1_main n R (by omega)
          rw [hR] at hA
          rw [hE, hd]
          simp only [List.length_cons, List.length_append]
          unfold cntA1L at ih ⊢
          rw [ht]
          cases R with
          | nil =>
            have h1 : lc [46] = 1 := rfl
            have h2 : (encW []).1.length = 1 := by simp [encW]
            omega
          | cons d u =>
            have ht' : tlA (d :: u) = 1 := by simp [tlA]
            have h1 : lc (46 :: d :: u) = 1 + lc (d :: u) := by simp [lc]
            rw [ht'] at ih
            omega

/-- On enc (D4: "." encodes as the root, 1 ≤ 3). -/
theorem enc_le_a1 (s : List Nat) : (enc s).1.length ≤ cntA1L s := by
  unfold enc
  by_cases h1 : s = [46]
  · subst h1; simp [encW, cntA1L, tlA, lc]
  · have := relA1_main s.length s (Nat.le_refl _)
    simpa [h1] using this

/-- A1's count is cntA1L of name's bytes before z. -/
theorem cntA1_eq (name : Int) (fn : Int → Int) (z : Int) : cntA1 name fn z = cntA1L (bsR name fn z 0) := by
  unfold cntA1 cntA1L tlA
  by_cases hz : 0 < z
  · have hk : (z - 0).toNat = (z - 1).toNat + 1 := by omega
    have hb : bsR name fn z 0 = bsN name fn ((z - 1).toNat + 1) 0 := by unfold bsR; rw [hk]
    rw [hb]
    simp [bsN, hz]
  · have hb : bsR name fn z 0 = [] := by
      unfold bsR
      have : (z - 0).toNat = 0 := by omega
      rw [this]; rfl
    rw [hb]; simp [hz, lc]

/-- Row 762 stage 3: for EVERY name, the 1.11.0 writer writes no more bytes than A1's count (no bug clause). -/
theorem cares_rel_a1 (name : Int) (fn : Int → Int) (z : Int) :
    (enc (bsR name fn z 0)).1.length ≤ cntA1 name fn z := by
  rw [cntA1_eq]; exact enc_le_a1 _

/-- The control ON the bug (`\.`, where the 1.11.0 count gives 2): A1's count is exactly the 3 bytes the writer writes. -/
example : cntA1L [92, 46] = (enc [92, 46]).1.length ∧ cntL [92, 46] = 2 := by
  refine ⟨by simp [cntA1L, tlA, lc, enc, encW, lab], by simp [cntL, tl, lastB, lc]⟩

/-- A1's cost (DESIGN-CARES-AGENT-FIX: one spare byte on a name ending in a real '.'): "a." needs 3, A1 gives 4. -/
example : (enc [97, 46]).1.length = 3 ∧ cntA1L [97, 46] = 4 := by
  refine ⟨by simp [enc, encW, lab], by simp [cntA1L, tlA, lc]⟩

end Brownfield.CRA1

#print axioms Brownfield.CRA1.relA1_main
#print axioms Brownfield.CRA1.enc_le_a1
#print axioms Brownfield.CRA1.cntA1_eq
#print axioms Brownfield.CRA1.cares_rel_a1
