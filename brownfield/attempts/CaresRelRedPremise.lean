/-
  STATUS-vir row 709 step 6, S6d (PREDICTIONS-CARES-RELATION): the relation OFF THE BUG, over the spec (no T term). For a name
  whose last label does not end on an escaped '.', the bytes p1's writer writes are no more than p1's count:
  |(enc s).1| ≤ cntK. Design: DESIGN-CARES-RELATION.md (be2e54f), its definitions checked by tools/cares_rel_check.py (5800a62).
-/
import Brownfield.GreenCaresV2
import Brownfield.GreenCaresCountV

namespace Brownfield.CR
open Brownfield.CS (lab encW enc lab_len)
open Brownfield.CK (lc cntK)
open Brownfield.SU (bsR bsN byt)

/-- The last byte, structurally. -/
def lastB : List Nat → Option Nat
  | [] => none
  | [b] => some b
  | _ :: c :: r => lastB (c :: r)

/-- lab's own scan ends at the list's end on an escape pair whose escaped byte is '.'. -/
def escEnd : List Nat → Bool
  | [] => false
  | [_] => false
  | b :: c :: r => if b = 46 then false else if b = 92 then (if r = [] then c == 46 else escEnd r) else escEnd (c :: r)

/-- The name is ON THE BUG: encW's recursion reaches a last label that ends on an escaped '.'. -/
def endsEscW (s : List Nat) : Prop :=
  match s with
  | [] => False
  | b :: r =>
    if b = 46 then False
    else if 63 < (lab (b :: r)).1.length then False
    else if (lab (b :: r)).2 = [] then escEnd (b :: r) = true
    else endsEscW ((lab (b :: r)).2.drop 1)
termination_by s.length
decreasing_by
  all_goals
    simp_wf
    have := lab_len (b :: r)
    simp only [List.length_cons, List.length_drop] at this ⊢
    omega

/-- D4's input (the name "." is the root). -/
def endsEscL (s : List Nat) : Prop := endsEscW (if s = [46] then [] else s)

/-- 1 unless the list is empty or ends on '.'. -/
def tl (s : List Nat) : Nat := if s ≠ [] ∧ lastB s ≠ some 46 then 1 else 0

/-- cares_count's value as a function of the bytes. -/
def cntL (s : List Nat) : Nat := 1 + lc s + tl s

/-- (A) the escape-pair count splits at lab's scan. -/
theorem lab_lc : ∀ s : List Nat, lc s = (lab s).1.length + lc (lab s).2
  | [] => by simp [lab, lc]
  | [b] => by by_cases h : b = 46 <;> simp [lab, lc, h]
  | b :: c :: r => by
    by_cases h46 : b = 46
    · simp [lab, h46]
    · by_cases h92 : b = 92
      · have := lab_lc r
        simp [lab, lc, h46, h92] <;> omega
      · have := lab_lc (c :: r)
        simp [lab, lc, h46, h92] <;> omega

/-- (B) the rest is empty or starts at a '.'. -/
theorem lab_rest : ∀ s : List Nat, (lab s).2 = [] ∨ ∃ R, (lab s).2 = 46 :: R
  | [] => by simp [lab]
  | [b] => by by_cases h : b = 46 <;> simp [lab, h]
  | b :: c :: r => by
    by_cases h46 : b = 46
    · subst h46; simp [lab]
    · by_cases h92 : b = 92
      · simpa [lab, h46, h92] using lab_rest r
      · simpa [lab, h46, h92] using lab_rest (c :: r)

/-- (C) the bytes are a prefix followed by the rest. -/
theorem lab_split : ∀ s : List Nat, ∃ raw, s = raw ++ (lab s).2
  | [] => ⟨[], by simp [lab]⟩
  | [b] => by
    by_cases h : b = 46
    · exact ⟨[], by simp [lab, h]⟩
    · exact ⟨[b], by simp [lab, h]⟩
  | b :: c :: r => by
    by_cases h46 : b = 46
    · exact ⟨[], by simp [lab, h46]⟩
    · by_cases h92 : b = 92
      · obtain ⟨raw, h⟩ := lab_split r
        exact ⟨92 :: c :: raw, by simpa [lab, h46, h92] using h⟩
      · obtain ⟨raw, h⟩ := lab_split (c :: r)
        exact ⟨b :: raw, by simpa [lab, h46, h92] using h⟩

/-- A nonempty suffix carries the last byte. -/
theorem lastB_append : ∀ (raw t : List Nat), t ≠ [] → lastB (raw ++ t) = lastB t
  | [], _, _ => rfl
  | [_], t, ht => by
    cases t with
    | nil => exact absurd rfl ht
    | cons d u => rfl
  | _ :: a' :: raw, t, ht => lastB_append (a' :: raw) t ht

/-- (D) a label ending without a separator ends on '.' only when that '.' is escaped. -/
theorem lab_end : ∀ s : List Nat, (lab s).2 = [] → lastB s = some 46 → escEnd s = true
  | [], _, h => by simp [lastB] at h
  | [b], hr, h => by
    by_cases h46 : b = 46
    · simp [lab, h46] at hr
    · simp [lastB] at h; exact absurd h h46
  | [b, c], hr, h => by
    by_cases h46 : b = 46
    · simp [lab, h46] at hr
    · simp [lastB] at h
      by_cases h92 : b = 92
      · simp [escEnd, h46, h92, h]
      · have hr' : (lab [c]).2 = [] := by simpa [lab, h46, h92] using hr
        simpa [escEnd, h46, h92] using lab_end [c] hr' (by simp [lastB, h])
  | b :: c :: d :: u, hr, h => by
    by_cases h46 : b = 46
    · simp [lab, h46] at hr
    · have h' : lastB (c :: d :: u) = some 46 := by simpa [lastB] using h
      by_cases h92 : b = 92
      · have hr' : (lab (d :: u)).2 = [] := by simpa [lab, h46, h92] using hr
        have h'' : lastB (d :: u) = some 46 := by simpa [lastB] using h'
        simpa [escEnd, h46, h92] using lab_end (d :: u) hr' h''
      · have hr' : (lab (c :: d :: u)).2 = [] := by simpa [lab, h46, h92] using hr
        simpa [escEnd, h46, h92] using lab_end (c :: d :: u) hr' h'

/-- MAIN: off the bug, encW writes no more bytes than the count (fuel n bounds the length, so the recursion is on n). -/
theorem rel_main : ∀ (n : Nat) (s : List Nat), s.length ≤ n → ¬ endsEscW s → (encW s).1.length ≤ cntL s
  | _, [], _, _ => by simp [encW, cntL, tl, lc]
  | 0, _ :: _, hn, _ => by simp at hn
  | n + 1, b :: r, hn, hb => by
    by_cases h46 : b = 46
    · simp [encW, h46]
    · by_cases h63 : 63 < (lab (b :: r)).1.length
      · simp [encW, h46, h63]
      · have hE : (encW (b :: r)).1 =
            (lab (b :: r)).1.length :: (lab (b :: r)).1 ++ (encW ((lab (b :: r)).2.drop 1)).1 := by
          simp only [encW, if_neg h46, if_neg h63]
        have hA := lab_lc (b :: r)
        rcases lab_rest (b :: r) with h0 | ⟨R, hR⟩
        · have hW : endsEscW (b :: r) = (escEnd (b :: r) = true) := by
            simp only [endsEscW, if_neg h46, if_neg h63, if_pos h0]
          clear hb; have hx : lastB (b :: r) ≠ some 46 := fun h => hb (by rw [hW]; exact lab_end (b :: r) h0 h)
          have hd : (lab (b :: r)).2.drop 1 = [] := by rw [h0]; rfl
          have h1 : (encW []).1 = [0] := by simp [encW]
          have ht : tl (b :: r) = 1 := by simp [tl, hx]
          have hl0 : lc ([] : List Nat) = 0 := rfl
          rw [h0] at hA
          rw [hE, hd, h1]
          simp only [List.length_cons, List.length_append, List.length_nil]
          unfold cntL; rw [ht]
          omega
        · have hne : (lab (b :: r)).2 ≠ [] := by rw [hR]; exact List.cons_ne_nil _ _
          have hd : (lab (b :: r)).2.drop 1 = R := by rw [hR]; rfl
          have hW : endsEscW (b :: r) = endsEscW R := by
            simp only [endsEscW, if_neg h46, if_neg h63, if_neg hne]
            exact congrArg endsEscW hd
          have hlen := lab_len (b :: r)
          rw [hR] at hlen
          simp only [List.length_cons] at hlen hn
          have ih := rel_main n R (by omega) (by rw [← hW]; exact hb)
          obtain ⟨raw, hraw⟩ := lab_split (b :: r)
          rw [hR] at hraw
          have hl : lastB (b :: r) = lastB (46 :: R) := by
            rw [hraw]; exact lastB_append raw _ (List.cons_ne_nil _ _)
          rw [hR] at hA
          rw [hE, hd]
          simp only [List.length_cons, List.length_append]
          unfold cntL at ih ⊢
          cases R with
          | nil =>
            have ht : tl (b :: r) = 0 := by simp [tl, hl, lastB]
            have h1 : lc [46] = 1 := rfl
            have h2 : (encW []).1.length = 1 := by simp [encW]
            rw [ht]; omega
          | cons d u =>
            have ht : tl (b :: r) = tl (d :: u) := by simp [tl, hl, lastB]
            have h1 : lc (46 :: d :: u) = 1 + lc (d :: u) := by simp [lc]
            rw [ht]; omega

/-- On enc (D4: "." encodes as the root, 1 ≤ 2). -/
theorem enc_le (s : List Nat) (h : ¬ endsEscL s) : (enc s).1.length ≤ cntL s := by
  unfold enc
  by_cases h1 : s = [46]
  · subst h1; simp [encW, cntL, tl, lastB, lc]
  · have := rel_main s.length s (Nat.le_refl _) (by simpa [endsEscL, h1] using h)
    simpa [h1] using this

/-- bsN's last byte is the byte at o + k. -/
theorem lastB_bsN (fr : Int) (ff : Int → Int) : ∀ (k : Nat) (o : Int), lastB (bsN fr ff (k + 1) o) = some (byt fr ff (o + k))
  | 0, o => by simp [bsN, lastB]
  | k + 1, o => by
    have h := lastB_bsN fr ff k (o + 1)
    have e : o + 1 + (k : Int) = o + ((k + 1 : Nat) : Int) := by omega
    rw [e] at h
    exact h

/-- The count is cntL of name's bytes before z. -/
theorem cntK_eq (name : Int) (fn : Int → Int) (z : Int) : cntK name fn z = cntL (bsR name fn z 0) := by
  unfold cntK cntL tl
  by_cases hz : 0 < z
  · have hk : (z - 0).toNat = (z - 1).toNat + 1 := by omega
    have hb : bsR name fn z 0 = bsN name fn ((z - 1).toNat + 1) 0 := by unfold bsR; rw [hk]
    have hl := lastB_bsN name fn (z - 1).toNat 0
    have e : (0 : Int) + ((z - 1).toNat : Int) = z - 1 := by omega
    rw [e] at hl
    rw [hb, hl]
    simp [bsN, hz]
  · have hb : bsR name fn z 0 = [] := by
      unfold bsR
      have : (z - 0).toNat = 0 := by omega
      rw [this]; rfl
    rw [hb]; simp [hz, lc]

/-- S6d: off the bug, p1's writer writes no more bytes than p1's count. -/
theorem cares_rel (name : Int) (fn : Int → Int) (z : Int) (h : ¬ endsEscL (bsR name fn z 0)) :
    (enc (bsR name fn z 0)).1.length ≤ cntK name fn z := by
  rw [cntK_eq]; exact enc_le _ h

/-- The control ON the bug (`\.`): the writer needs 3 bytes and the count gives 2, and the name is on the bug. -/
example : (enc [92, 46]).1.length = 3 ∧ cntL [92, 46] = 2 ∧ endsEscL [92, 46] := by
  refine ⟨by simp [enc, encW, lab], by simp [cntL, tl, lastB, lc], ?_⟩
  simp [endsEscL, endsEscW, lab, escEnd]

#print axioms rel_main
#print axioms enc_le
#print axioms cntK_eq
#print axioms cares_rel

end Brownfield.CR
