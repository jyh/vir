/-
  row 1098, step 1 (PREDICTIONS-SUDO-BUFFER): WHAT THE LOOP OF CVE-2021-3156 HAS WRITTEN WHEN IT IS REFUSED, over T's plain CAP-VAR term (the one of SudoP1ExactUp.lean).
  - Part 1: `p1Pre l k`, a list for every l and k: what the loop writes, in order, until it has its k arguments or would read behind the cells l. Where `p1Out` has a text, it is that text (`p1Pre_of_out`).
  - Part 2: `fault3` once more, with the bytes that are written kept in the post: at the refused access the buffer holds the first Lu bytes of `p1Pre` from its start, and behind them what it held (`p1u_fault_pre`). The steps and the doors are SudoP1ExactUp.lean's.
  - Part 3: such a buffer, cell by cell.
  What it does NOT say: which of the four doors is reached, and that these bytes are a part of the right text (from the first hit of the bug on they are not).
-/
import Brownfield.SudoP1ExactUp

namespace Brownfield.UPB
open VIRC VIRL1 VIRL2
open Brownfield.SU (bsR bsR_succ bsR_end byt isSp put put_nil)
open Brownfield.TF (TripleF)
open Brownfield.SP1 (p1Out p1Out_zero p1Out_nul p1Out_keep p1Out_sp p1Out_esc map_some load_outLF load_outRF)
open Brownfield.UP (eUp')
open Brownfield.UPX

/-! ## 1. The list -/

/-- What the loop writes, with k arguments still to read from the cells l, until it has them or would read behind l. A backslash in the last cell is not written: the loop looks at the cell behind it first. -/
def p1Pre : List Nat → Nat → List Nat
  | _, 0 => []
  | [], _ + 1 => []
  | [b], _ + 1 => if b = 0 then [32] else if b = 92 then [] else [b]
  | b :: c :: r, k + 1 =>
    if b = 0 then 32 :: p1Pre (c :: r) k
    else if b = 92 ∧ isSp c = false then c :: p1Pre r (k + 1)
    else b :: p1Pre (c :: r) (k + 1)
termination_by structural l => l

theorem p1Pre_zero (l : List Nat) : p1Pre l 0 = [] := by
  cases l with
  | nil => rfl
  | cons b l => cases l <;> rfl

theorem p1Pre_nil (k : Nat) : p1Pre [] k = [] := by
  cases k <;> rfl

theorem p1Pre_nul (l : List Nat) (k : Nat) : p1Pre (0 :: l) (k + 1) = 32 :: p1Pre l k := by
  cases l with
  | nil => rw [p1Pre_nil]; simp [p1Pre]
  | cons c r => simp [p1Pre]

theorem p1Pre_keep {b : Nat} (h0 : b ≠ 0) (h : b ≠ 92) (l : List Nat) (k : Nat) : p1Pre (b :: l) (k + 1) = b :: p1Pre l (k + 1) := by
  cases l with
  | nil => simp [p1Pre, h0, h]
  | cons c r => simp [p1Pre, h0, h]

theorem p1Pre_bs_end (k : Nat) : p1Pre [92] (k + 1) = [] := by simp [p1Pre]

theorem p1Pre_sp {c : Nat} (hc : isSp c = true) (r : List Nat) (k : Nat) : p1Pre (92 :: c :: r) (k + 1) = 92 :: p1Pre (c :: r) (k + 1) := by
  simp [p1Pre, hc]

theorem p1Pre_esc {c : Nat} (hc : isSp c = false) (r : List Nat) (k : Nat) : p1Pre (92 :: c :: r) (k + 1) = c :: p1Pre r (k + 1) := by
  simp [p1Pre, hc]

/-- **Where the loop has a text, that is what it writes.** -/
theorem p1Pre_of_out : ∀ (l : List Nat) (k : Nat) (S : List Nat), p1Out l k = some S → p1Pre l k = S
  | l, 0, S, h => by
    rw [p1Out_zero] at h
    rw [p1Pre_zero]
    exact Option.some.inj h
  | [], k + 1, S, h => by simp [p1Out] at h
  | [b], k + 1, S, h => by
    simp only [p1Out] at h
    split at h
    · next hb =>
      obtain ⟨rfl, rfl⟩ := hb
      obtain rfl := Option.some.inj h
      simp [p1Pre]
    · simp at h
  | b :: c :: r, k + 1, S, h => by
    by_cases h0 : b = 0
    · subst h0
      rw [p1Out_nul] at h
      obtain ⟨s, h', rfl⟩ := map_some h
      rw [p1Pre_nul, p1Pre_of_out (c :: r) k s h']
    · by_cases h9 : b = 92
      · subst h9
        cases hs : isSp c with
        | true =>
          rw [p1Out_sp hs] at h
          obtain ⟨s, h', rfl⟩ := map_some h
          rw [p1Pre_sp hs, p1Pre_of_out (c :: r) (k + 1) s h']
        | false =>
          rw [p1Out_esc hs] at h
          obtain ⟨s, h', rfl⟩ := map_some h
          rw [p1Pre_esc hs, p1Pre_of_out r (k + 1) s h']
      · rw [p1Out_keep h0 h9] at h
        obtain ⟨s, h', rfl⟩ := map_some h
        rw [p1Pre_keep h0 h9, p1Pre_of_out (c :: r) (k + 1) s h']

theorem take_full {P R : List Nat} {n : Nat} (h : P.length = n) : (P ++ R).take n = P := by
  rw [List.take_append_of_le_length (Nat.le_of_eq h.symm), List.take_of_length_le (Nat.le_of_eq h)]

theorem take_end {P : List Nat} {n : Nat} (h : P.length ≤ n) : (P ++ []).take n = P := by
  rw [List.append_nil, List.take_of_length_le h]

/-! ## 2. The run up to the refused access -/

/-- SudoP1Exact.lean's `Behind2`, the first cell behind one of the two buffers, with the contents g of `user_args` said. -/
def BehindP (fr ua : Int) (Lf Lu : Nat) (ff g : Int → Int) : Atom₂ → Assn := fun v σ =>
  (v = .pair (.const (.cap fr)) (.const (.int (Lf : Int))) ∨ v = .pair (.const (.cap ua)) (.const (.int (Lu : Int)))) ∧ (RegionAt fr Lf ff ∗ RegionAt ua Lu g) σ

section
variable {fr ua : Int} {Lf Lu : Nat} {ff : Int → Int} {sz kk sa ka : BitVec 64} {t o : Int} {g : Int → Int}

theorem out3P (h : o = Lf) : TQ.flt fr ua Lf Lu ff (BehindP fr ua Lf Lu ff g) 3 sz kk sa ka t o g := by
  obtain ⟨as, τ, e, h1, h2⟩ := door3.flt fr ua Lf Lu ff (BehindP fr ua Lf Lu ff g) sz kk sa ka t o g
  exact h2 (load_outLF h1 (by omega) fun σ hσ => ⟨Or.inl (by rw [h]), hσ⟩)

theorem out5P (h : o + 1 = Lf) : TQ.flt fr ua Lf Lu ff (BehindP fr ua Lf Lu ff g) 5 sz kk sa ka t o g := by
  obtain ⟨as, τ, e, h1, h2⟩ := door5.flt fr ua Lf Lu ff (BehindP fr ua Lf Lu ff g) sz kk sa ka t o g
  exact h2 (load_outLF h1 (by omega) fun σ hσ => ⟨Or.inl (by rw [h]), hσ⟩)

theorem out9P (h0 : 0 ≤ t) (ho : 0 ≤ o) (hoL : o < Lf) (h : t = Lu) : TQ.flt fr ua Lf Lu ff (BehindP fr ua Lf Lu ff g) 9 sz kk sa ka t o g := by
  obtain ⟨as, τ, e, h1, h2⟩ := door9.flt fr ua Lf Lu ff (BehindP fr ua Lf Lu ff g) sz kk sa ka t o g h0 ho hoL
  exact h2 (load_outRF h1 (by omega) fun σ hσ => ⟨Or.inr (by rw [show t + 1 - 1 = (Lu : Int) by omega]), hσ⟩)

theorem out10P (h0 : 0 ≤ t) (h : t = Lu) : TQ.flt fr ua Lf Lu ff (BehindP fr ua Lf Lu ff g) 10 sz kk sa ka t o g := by
  obtain ⟨as, τ, e, h1, h2⟩ := door10.flt fr ua Lf Lu ff (BehindP fr ua Lf Lu ff g) sz kk sa ka t o g h0
  exact h2 (load_outRF h1 (by omega) fun σ hσ => ⟨Or.inr (by rw [show t + 1 - 1 = (Lu : Int) by omega]), hσ⟩)

end

/-- **`fault3` with the bytes:** P is written, and W is what will be: the first Lu bytes of P and of what the loop writes from here. -/
theorem fault3P {fr ua : Int} {Lf Lu : Nat} {ff fu : Int → Int} {W : List Nat} (sz kk sa : BitVec 64) :
    ∀ (m : Nat) (t o : Int) (P : List Nat) (ka : BitVec 64) (n : Nat), m = ((Lf : Int) - o).toNat → 0 ≤ o → o ≤ Lf → (P.length : Int) = t → t ≤ Lu → ka.toNat = n + 1 →
      (∀ R, p1Out (bsR fr ff Lf o) (n + 1) = some R → Lu < P.length + R.length) → W = (P ++ p1Pre (bsR fr ff Lf o) (n + 1)).take Lu →
      TQ.flt fr ua Lf Lu ff (BehindP fr ua Lf Lu ff (put ua W fu)) 3 sz kk sa ka t o (put ua P fu) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro t o P ka n hm ho hoL' hP htL hka hp hW
    have full : t = Lu → W = P := fun h => hW.trans (take_full (by omega))
    have stop : p1Pre (bsR fr ff Lf o) (n + 1) = [] → W = P := fun h => by
      rw [hW, h]
      exact take_end (by omega)
    have push : ∀ (x : Nat) (l : List Nat) (k : Nat), p1Pre (bsR fr ff Lf o) (n + 1) = x :: p1Pre l k → W = (P ++ [x] ++ p1Pre l k).take Lu := fun x l k h => by
      rw [hW, h, List.append_assoc, List.singleton_append]
    rcases Int.lt_or_eq_of_le hoL' with hoL | hoe
    · have hr := bsR_succ fr ff Lf o hoL
      by_cases h0 : byt fr ff o = 0
      · refine s3_10.flt ho hoL h0 ?_
        rcases Int.lt_or_eq_of_le htL with htl | hte
        · have hka' : (ka + BitVec.ofNat 64 18446744073709551615).toNat = n := by rw [toNat_dec64 ka (by omega)]; omega
          refine s10_1.flt (by omega) htl ho hoL hP ?_
          cases n with
          | zero =>
            exfalso
            have i := hp [32] (by rw [hr, h0, p1Out_nul, p1Out_zero]; first | done | rfl)
            simp only [List.length_cons, List.length_nil] at i
            omega
          | succ n =>
            exact s1_3.flt hka' (ih _ (by omega) (t + 1) (o + 1) (P ++ [32]) _ n rfl (by omega) (by omega) (by simp; omega) (by omega) hka' (fun R hR => by
              have i := hp (32 :: R) (by rw [hr, h0, p1Out_nul, hR]; first | done | rfl)
              simp only [List.length_append, List.length_cons, List.length_nil] at i ⊢
              omega) (push 32 _ _ (by rw [hr, h0, p1Pre_nul])))
        · rw [full hte]
          exact out10P (by omega) hte
      · by_cases h9 : byt fr ff o = 92
        · rcases Int.lt_or_eq_of_le (show o + 1 ≤ (Lf : Int) by omega) with ho1 | ho1
          · have hr1 := bsR_succ fr ff Lf (o + 1) ho1
            cases hc : isSp (byt fr ff (o + 1)) with
            | true =>
              refine s3_4.flt ho hoL h0 (s4_5.flt ho hoL h9 (s5_9.flt ho ho1 hc ?_))
              rcases Int.lt_or_eq_of_le htL with htl | hte
              · exact s9_3.flt (by omega) htl ho hoL hP (ih _ (by omega) (t + 1) (o + 1) (P ++ [byt fr ff o]) ka n rfl (by omega) (by omega) (by simp; omega) (by omega) hka (fun R hR => by
                  have i := hp (92 :: R) (by rw [hr, h9, hr1, p1Out_sp hc, ← hr1, hR]; first | done | rfl)
                  simp only [List.length_append, List.length_cons, List.length_nil] at i ⊢
                  omega) (push _ _ _ (by rw [hr, h9, hr1, p1Pre_sp hc])))
              · rw [full hte]
                exact out9P (by omega) ho hoL hte
            | false =>
              refine s3_4.flt ho hoL h0 (s4_5.flt ho hoL h9 (s5_8.flt ho ho1 hc (s8_9.flt ho hoL ?_)))
              rcases Int.lt_or_eq_of_le htL with htl | hte
              · exact s9_3.flt (by omega) htl (by omega) ho1 hP (ih _ (by omega) (t + 1) (o + 1 + 1) (P ++ [byt fr ff (o + 1)]) ka n rfl (by omega) (by omega) (by simp; omega) (by omega) hka (fun R hR => by
                  have i := hp (byt fr ff (o + 1) :: R) (by rw [hr, h9, hr1, p1Out_esc hc, hR]; first | done | rfl)
                  simp only [List.length_append, List.length_cons, List.length_nil] at i ⊢
                  omega) (push _ _ _ (by rw [hr, h9, hr1, p1Pre_esc hc])))
              · rw [full hte]
                exact out9P (by omega) (by omega) ho1 hte
          · rw [stop (by rw [hr, h9, ho1, bsR_end, p1Pre_bs_end])]
            exact s3_4.flt ho hoL h0 (s4_5.flt ho hoL h9 (out5P ho1))
        · refine s3_4.flt ho hoL h0 (s4_9.flt ho hoL h9 ?_)
          rcases Int.lt_or_eq_of_le htL with htl | hte
          · exact s9_3.flt (by omega) htl ho hoL hP (ih _ (by omega) (t + 1) (o + 1) (P ++ [byt fr ff o]) ka n rfl (by omega) (by omega) (by simp; omega) (by omega) hka (fun R hR => by
              have i := hp (byt fr ff o :: R) (by rw [hr, p1Out_keep h0 h9, hR]; first | done | rfl)
              simp only [List.length_append, List.length_cons, List.length_nil] at i ⊢
              omega) (push _ _ _ (by rw [hr, p1Pre_keep h0 h9])))
          · rw [full hte]
            exact out9P (by omega) ho hoL hte
    · rw [stop (by rw [hoe, bsR_end, p1Pre_nil])]
      exact out3P hoe

/-- **The call, where `p1Out` has no text that fits:** the run reaches a refused load, and `user_args` holds the first Lu bytes of `p1Pre` and behind them what it held. -/
theorem p1u_fault_pre {ua fr size k : Int} {Lu Lf : Nat} {fu ff : Int → Int} (hk : (BitVec.ofInt 64 k).toNat ≠ 0)
    (h : ¬ ∃ S, p1Out (bsR fr ff Lf 0) (BitVec.ofInt 64 k).toNat = some S ∧ S.length ≤ Lu) :
    TripleF (RegionAt fr Lf ff ∗ RegionAt ua Lu fu) (eUp' ua size fr k) (BehindP fr ua Lf Lu ff (put ua ((p1Pre (bsR fr ff Lf 0) (BitVec.ofInt 64 k).toNat).take Lu) fu)) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hk
  have hn' : (BitVec.ofInt 64 k).toNat = n + 1 := hn
  rw [hn'] at h ⊢
  have H := fault3P (fr := fr) (ua := ua) (Lf := Lf) (Lu := Lu) (ff := ff) (fu := fu) (W := (p1Pre (bsR fr ff Lf 0) (n + 1)).take Lu)
    (BitVec.ofInt 64 size) (BitVec.ofInt 64 k) (BitVec.ofInt 64 size) _ 0 0 [] (BitVec.ofInt 64 k) n rfl
    (Int.le_refl 0) (by omega) (by simp) (by omega) hn' (fun R hR => by
      have hl : ¬ R.length ≤ Lu := fun hl => h ⟨R, hR, hl⟩
      simp only [List.length_nil]
      omega) (by rw [List.nil_append])
  rw [put_nil] at H
  exact e0.flt hn' H

/-! ## 3. Cell by cell -/

/-- Cell i of a buffer with the first n bytes of W written from its start. -/
theorem put_take_at (ua : Int) (W : List Nat) (fu : Int → Int) {n i : Nat} (hi : i < n) :
    put ua (W.take n) fu (ua + (i : Int)) = if i < W.length then ((W.getD i 0 : Nat) : Int) else fu (ua + (i : Int)) := by
  have hl : (W.take n).length = min n W.length := List.length_take
  have e : (ua + (i : Int) - ua).toNat = i := by omega
  show (if ua ≤ ua + (i : Int) ∧ ua + (i : Int) < ua + ((W.take n).length : Int) then (((W.take n).getD (ua + (i : Int) - ua).toNat 0 : Nat) : Int) else fu (ua + (i : Int))) = _
  by_cases h : i < W.length
  · have h' : i < (W.take n).length := by rw [hl]; exact Nat.lt_min.2 ⟨hi, h⟩
    rw [if_pos ⟨by omega, by omega⟩, if_pos h, e, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi]
  · have h' : ¬ i < (W.take n).length := by rw [hl]; exact fun h' => h (Nat.lt_min.1 h').2
    rw [if_neg (by omega), if_neg h]

end Brownfield.UPB

#print axioms Brownfield.UPB.p1Pre_of_out
#print axioms Brownfield.UPB.p1u_fault_pre
#print axioms Brownfield.UPB.put_take_at
