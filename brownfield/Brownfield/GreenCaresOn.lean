/-
  Row 1115 (PREDICTIONS-CARES-OWN, OW2): the relation ON THE BUG, over the spec (no T term), the other half of GreenCaresRel.lean.
  ON THE BUG is `endsEscL`: the writer accepts the name (no empty label, no label over 63 bytes) and the name ends on an escaped '.' (no closing dot behind it). The acceptance is part of the definition, which follows `encW`'s two refusals; it is no result (row 1118's read).
  For such a name the specification of the writer accepts the name (by the definition), its bytes are ONE more
  than the count of c-ares 1.11.0, and the last of them is a 0: `enc_on`. With `enc_le`, for every name: the bytes are more than
  the count exactly on the bug (`enc_gt_iff`). The definitions were asked first, by tools/cares_own_check.py.
-/
import Brownfield.GreenCaresRel

namespace Brownfield.CR
open Brownfield.CS (lab encW enc lab_len)
open Brownfield.CK (lc cntK)
open Brownfield.SU (bsR bsN byt)

/-- A scan that ends on an escaped '.' ends on the byte '.'. -/
theorem escEnd_last : ∀ s : List Nat, escEnd s = true → lastB s = some 46
  | [], h => by simp [escEnd] at h
  | [_], h => by simp [escEnd] at h
  | [b, c], h => by
    by_cases h46 : b = 46
    · simp [escEnd, h46] at h
    · by_cases h92 : b = 92
      · have hc : c = 46 := by simpa [escEnd, h46, h92] using h
        simp [lastB, hc]
      · simp [escEnd, h46, h92] at h
  | b :: c :: d :: u, h => by
    by_cases h46 : b = 46
    · simp [escEnd, h46] at h
    · by_cases h92 : b = 92
      · have h' : escEnd (d :: u) = true := by simpa [escEnd, h46, h92] using h
        simpa [lastB] using escEnd_last (d :: u) h'
      · have h' : escEnd (c :: d :: u) = true := by simpa [escEnd, h46, h92] using h
        simpa [lastB] using escEnd_last (c :: d :: u) h'

/-- The last byte is the byte at the last place. -/
theorem lastB_getD : ∀ (l : List Nat) (b : Nat), lastB l = some b → ∀ k : Nat, l.length = k + 1 → l.getD k 0 = b
  | [], _, h, _, _ => by simp [lastB] at h
  | [a], b, h, k, hk => by
    have e : [a].length = 1 := rfl
    have hk0 : k = 0 := by omega
    have hab : a = b := by simpa [lastB] using h
    subst hk0
    subst hab
    simp
  | a :: c :: r, b, h, k, hk => by
    have e : (a :: c :: r).length = (c :: r).length + 1 := rfl
    have e' : (c :: r).length = r.length + 1 := rfl
    cases k with
    | zero => omega
    | succ k =>
      have ih := lastB_getD (c :: r) b (by simpa [lastB] using h) k (by omega)
      rw [List.getD_eq_getElem?_getD] at ih ⊢
      rw [List.getElem?_cons_succ]
      exact ih

/-- MAIN, ON THE BUG: encW accepts the name, writes one byte more than the count, and the last byte is a 0 (the recursion is `rel_main`'s, on the fuel n). -/
theorem rel_on : ∀ (n : Nat) (s : List Nat), s.length ≤ n → endsEscW s →
    (encW s).1.length = cntL s + 1 ∧ (encW s).2 = true ∧ lastB (encW s).1 = some 0
  | _, [], _, h => by simp [endsEscW] at h
  | 0, _ :: _, hn, _ => by simp at hn
  | n + 1, b :: r, hn, hb => by
    by_cases h46 : b = 46
    · have hW : endsEscW (b :: r) = False := by simp only [endsEscW, if_pos h46]
      exact (Eq.mp hW hb).elim
    · by_cases h63 : 63 < (lab (b :: r)).1.length
      · have hW : endsEscW (b :: r) = False := by simp only [endsEscW, if_neg h46, if_pos h63]
        exact (Eq.mp hW hb).elim
      · have hE1 : (encW (b :: r)).1 =
            (lab (b :: r)).1.length :: (lab (b :: r)).1 ++ (encW ((lab (b :: r)).2.drop 1)).1 := by
          simp only [encW, if_neg h46, if_neg h63]
        have hE2 : (encW (b :: r)).2 = (encW ((lab (b :: r)).2.drop 1)).2 := by
          simp only [encW, if_neg h46, if_neg h63]
        have hA := lab_lc (b :: r)
        rcases lab_rest (b :: r) with h0 | ⟨R, hR⟩
        · have hW : endsEscW (b :: r) = (escEnd (b :: r) = true) := by
            simp only [endsEscW, if_neg h46, if_neg h63, if_pos h0]
          have hx : lastB (b :: r) = some 46 := escEnd_last (b :: r) (Eq.mp hW hb)
          have hd : (lab (b :: r)).2.drop 1 = [] := by rw [h0]; rfl
          have h1 : (encW []).1 = [0] := by simp [encW]
          have h2 : (encW []).2 = true := by simp [encW]
          have ht : tl (b :: r) = 0 := by simp [tl, hx]
          have hl0 : lc ([] : List Nat) = 0 := rfl
          rw [h0] at hA
          rw [hE1, hE2, hd, h1, h2]
          refine ⟨?_, rfl, ?_⟩
          · simp only [List.length_cons, List.length_append, List.length_nil]
            unfold cntL; rw [ht]
            omega
          · exact lastB_append ((lab (b :: r)).1.length :: (lab (b :: r)).1) [0] (List.cons_ne_nil _ _)
        · have hne : (lab (b :: r)).2 ≠ [] := by rw [hR]; exact List.cons_ne_nil _ _
          have hd : (lab (b :: r)).2.drop 1 = R := by rw [hR]; rfl
          have hW : endsEscW (b :: r) = endsEscW R := by
            simp only [endsEscW, if_neg h46, if_neg h63, if_neg hne]
            exact congrArg endsEscW hd
          have hlen := lab_len (b :: r)
          rw [hR] at hlen
          simp only [List.length_cons] at hlen hn
          have hRb : endsEscW R := Eq.mp hW hb
          obtain ⟨ih1, ih2, ih3⟩ := rel_on n R (by omega) hRb
          obtain ⟨raw, hraw⟩ := lab_split (b :: r)
          rw [hR] at hraw
          have hl : lastB (b :: r) = lastB (46 :: R) := by
            rw [hraw]; exact lastB_append raw _ (List.cons_ne_nil _ _)
          rw [hR] at hA
          rw [hE1, hE2, hd]
          cases R with
          | nil => exact absurd hRb (by simp [endsEscW])
          | cons d u =>
            have ht : tl (b :: r) = tl (d :: u) := by simp [tl, hl, lastB]
            have h1 : lc (46 :: d :: u) = 1 + lc (d :: u) := by simp [lc]
            have hne' : (encW (d :: u)).1 ≠ [] := List.length_pos_iff.1 (by omega)
            refine ⟨?_, ih2, ?_⟩
            · simp only [List.length_cons, List.length_append]
              unfold cntL at ih1 ⊢
              rw [ht]
              omega
            · exact (lastB_append ((lab (b :: r)).1.length :: (lab (b :: r)).1) (encW (d :: u)).1 hne').trans ih3

/-- **`enc_on`: ON THE BUG the specification accepts the name, its bytes are ONE more than the count of c-ares 1.11.0, and the last of them is a 0.** -/
theorem enc_on (s : List Nat) (h : endsEscL s) :
    (enc s).1.length = cntL s + 1 ∧ (enc s).2 = true ∧ lastB (enc s).1 = some 0 := by
  unfold enc
  by_cases h1 : s = [46]
  · subst h1
    simp [endsEscL, endsEscW] at h
  · have := rel_on s.length s (Nat.le_refl _) (by simpa [endsEscL, h1] using h)
    simpa [h1] using this

/-- **For every name: the bytes are more than the count exactly on the bug.** -/
theorem enc_gt_iff (s : List Nat) : cntL s < (enc s).1.length ↔ endsEscL s := by
  constructor
  · intro h
    exact Classical.byContradiction fun hn => by
      have := enc_le s hn
      omega
  · intro h
    have := (enc_on s h).1
    omega

/-- `\.` is on the bug, and its count is 2 (its bytes are 3: `encDot`). -/
theorem on_dot : endsEscL [92, 46] := by simp [endsEscL, endsEscW, lab, escEnd]

theorem cnt_dot : cntL [92, 46] = 2 := by simp [cntL, tl, lastB, lc]

/-- The same on a name with two labels, `a.\.`: 5 bytes, and the count is 4. -/
example : (enc [97, 46, 92, 46]).1 = [1, 97, 1, 46, 0] ∧ cntL [97, 46, 92, 46] = 4 ∧ endsEscL [97, 46, 92, 46] := by
  refine ⟨by simp [enc, encW, lab], by simp [cntL, tl, lastB, lc], ?_⟩
  simp [endsEscL, endsEscW, lab, escEnd]

#print axioms escEnd_last
#print axioms lastB_getD
#print axioms rel_on
#print axioms enc_on
#print axioms enc_gt_iff

end Brownfield.CR
