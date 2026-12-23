/-
  STATUS-vir row 709 step 4, value stage CV2 (PREDICTIONS-CARES-VALUE-2, b228c5c): p2's writer's VALUE over T's UNMODIFIED
  --movechk term. The whole-name spec `encW`/`enc` (D4); the outer loop `o4V`, whose body runs CV1's c8V and c19V once each; the
  exits (-1 at a leading '.' or a label over 63; the final zero and the length otherwise); the D4 start; and the claim. The test,
  store and return forms were read from the probe bf-370 (attempts/CaresV2Probe.lean).
-/
import Brownfield.GreenCaresV1

namespace Brownfield.CS
open VIRC VIRL1 VIRL2
open Brownfield.SL (NoZ sext8_ne sext8_eq not_dec_true)
open Brownfield.SU (PostV bsR bsN bsR_succ bsR_end byt put put_nil put_snoc dec_false)

/-! ## The spec -/

/-- Helper 1: the scan's label and rest together are no longer than its bytes. -/
theorem lab_len : ∀ s : List Nat, (lab s).1.length + (lab s).2.length ≤ s.length
  | [] => by simp [lab]
  | [b] => by by_cases h : b = 46 <;> simp [lab, h]
  | b :: c :: r => by
    have h1 := lab_len r
    have h2 := lab_len (c :: r)
    simp only [List.length_cons] at h2
    by_cases h46 : b = 46
    · simp [lab, h46]
    · by_cases h92 : b = 92
      · simp [lab, h46, h92] <;> omega
      · simp [lab, h46, h92] <;> omega

/-- What the writer writes into q0 for a name's bytes before its NUL (also on -1), and whether it returns its length (true)
  or -1 (false): the final zero at the end; -1 at a '.' where a label starts, or at a label over 63 bytes (before its length
  byte); otherwise the label's length byte and bytes, then the rest after its '.'. -/
def encW (s : List Nat) : List Nat × Bool :=
  match s with
  | [] => ([0], true)
  | b :: r =>
    if b = 46 then ([], false)
    else if 63 < (lab (b :: r)).1.length then ([], false)
    else ((lab (b :: r)).1.length :: (lab (b :: r)).1 ++ (encW ((lab (b :: r)).2.drop 1)).1,
      (encW ((lab (b :: r)).2.drop 1)).2)
termination_by s.length
decreasing_by
  all_goals
    simp_wf
    have := lab_len (b :: r)
    simp only [List.length_cons, List.length_drop] at this ⊢
    omega

/-- D4: the name "." is the root. -/
def enc (s : List Nat) : List Nat × Bool := encW (if s = [46] then [] else s)

/-- The writer's return: the bytes written, or -1. -/
def retC (x : List Nat × Bool) : BitVec 32 := if x.2 then BitVec.ofNat 32 x.1.length else BitVec.ofInt 32 (-1)

/-- CX4's control: `\.` encodes as one label holding '.', then the root, 3 bytes (step 3's NeedC). -/
example : enc [92, 46] = ([1, 46, 0], true) := by simp [enc, encW, lab]

/-- Helper 2: a label is no longer than name's bytes from its start. -/
theorem labR_le (name : Int) (fn : Int → Int) (z m : Int) : (lab (bsR name fn z m)).1.length ≤ (z - m).toNat := by
  have h := lab_len (bsR name fn z m)
  have hl : ∀ k o, (bsN name fn k o).length = k := by
    intro k
    induction k with
    | zero => intro o; rfl
    | succ k ih => intro o; simp [bsN, ih]
  have : (bsR name fn z m).length = (z - m).toNat := hl _ _
  omega

/-- Helper 3: block 16's `len > 63` read back, for a count under 2^64. -/
theorem rd63 {C : Nat} (hC : C < 2 ^ 64) : Cmp.ult.ap (63#64) (BitVec.ofNat 64 C) = decide (63 < C) := by
  have hC' : C % 18446744073709551616 = C := Nat.mod_eq_of_lt hC
  show BitVec.ult _ _ = _
  simp [BitVec.ult, hC']

/-- Helper 4: block 18's length byte, `(unsigned char)len`, for a count of at most 63. -/
theorem lenbyte {C : Nat} (h : C ≤ 63) : (BitVec.setWidth 8 (BitVec.ofNat 64 C)).toNat = C := by
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.reducePow]
  omega

/-- Helper 5: block 31's return, `(int)(q − q0)` with q one past the final zero. -/
theorem ret_ok (n : Nat) (t : Int) (h : (n : Int) = t + 1) :
    BitVec.setWidth 32 (BitVec.ofInt 64 (t + 1 - 0)) = BitVec.ofNat 32 n := by
  rw [show t + 1 - 0 = ((n : Nat) : Int) by omega, BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.reducePow]
  omega

/-! ## The value lemmas: v0 = bv32 (retC (Out, Ok)), hU = put q0 Out fq, fixed for the run -/

section
variable (name q0 : Int) (Ln Lq : Nat) (fn fq : Int → Int)

/-- Block 32 (return): `ret retval`, into PostV, when retval is the spec's return and q0 holds Out. -/
theorem v32 (Out : List Nat) (Ok : Bool) (rv : BitVec 32) (ln : BitVec 64) (t m p : Int) (b15 b31 : Bool)
    (hrv : rv = retC (Out, Ok)) :
    TCV name q0 Ln Lq fn (bv32 (retC (Out, Ok))) (put q0 Out fq) 32 rv ln t m p b15 b31 (put q0 Out fq) := by
  subst hrv
  unfold TCV; refine goRC rfl rfl ?_; unfold dRetC
  vrunV FatC_subst; exact ret_rule' rfl (fun _ h => ⟨rfl, h⟩)

/-- Blocks 6 and 17: retval := -1, then block 32; q0 holds what was written before. -/
theorem v6 (P : List Nat) (rv : BitVec 32) (ln : BitVec 64) (t m p : Int) (b15 b31 : Bool) :
    TCV name q0 Ln Lq fn (bv32 (retC (P, false))) (put q0 P fq) 6 rv ln t m p b15 b31 (put q0 P fq) := by
  unfold TCV; refine goC 6 rfl rfl rfl ?_; vrunV FatC_subst
  exact jC (v32 name q0 Ln Lq fn fq P false _ ln t m p b15 b31 (by rw [show retC (P, false) = BitVec.ofInt 32 (-1) by simp [retC]]; exact (by decide : (4294967295#32 : BitVec 32) = BitVec.ofInt 32 (-1)))) rfl rfl

theorem v17 (P : List Nat) (rv : BitVec 32) (ln : BitVec 64) (t m p : Int) (b15 b31 : Bool) :
    TCV name q0 Ln Lq fn (bv32 (retC (P, false))) (put q0 P fq) 17 rv ln t m p b15 b31 (put q0 P fq) := by
  unfold TCV; refine goC 17 rfl rfl rfl ?_; vrunV FatC_subst
  exact jC (v32 name q0 Ln Lq fn fq P false _ ln t m p b15 b31 (by rw [show retC (P, false) = BitVec.ofInt 32 (-1) by simp [retC]]; exact (by decide : (4294967295#32 : BitVec 32) = BitVec.ofInt 32 (-1)))) rfl rfl

/-- Block 31: the final zero at t (P ++ [0]), retval := t + 1, then block 32. -/
theorem v31 (P : List Nat) (rv : BitVec 32) (ln : BitVec 64) (t m p : Int) (b15 b31 : Bool) (h0 : 0 ≤ t)
    (htL : t < (Lq : Int)) (hP : (P.length : Int) = t) :
    TCV name q0 Ln Lq fn (bv32 (retC (P ++ [0], true))) (put q0 (P ++ [0]) fq) 31 rv ln t m p b15 b31 (put q0 P fq) := by
  unfold TCV; refine goC 31 rfl rfl rfl ?_; vrunV FatC_subst
  rw [show Function.update (put q0 P fq) (q0 + t) 0 = put q0 (P ++ [0]) fq from (put_snoc q0 P fq 0 hP).symm]
  exact jC (v32 name q0 Ln Lq fn fq (P ++ [0]) true _ ln _ m p b15 b31
    ((ret_ok ((P ++ [0]).length) t (by simp; omega)).trans
      (show BitVec.ofNat 32 (P ++ [0]).length = retC (P ++ [0], true) by simp [retC]))) rfl rfl

/-- Blocks 30 and 28: straight to block 31. -/
theorem v30 (P : List Nat) (rv : BitVec 32) (ln : BitVec 64) (t m p : Int) (b15 b31 : Bool) (h0 : 0 ≤ t)
    (htL : t < (Lq : Int)) (hP : (P.length : Int) = t) :
    TCV name q0 Ln Lq fn (bv32 (retC (P ++ [0], true))) (put q0 (P ++ [0]) fq) 30 rv ln t m p b15 b31 (put q0 P fq) := by
  unfold TCV; refine goC 30 rfl rfl rfl ?_; vrunV FatC_subst
  exact jC (v31 name q0 Ln Lq fn fq P _ _ _ _ _ _ _ h0 htL hP) rfl rfl

theorem v28 (P : List Nat) (rv : BitVec 32) (ln : BitVec 64) (t m p : Int) (b15 b31 : Bool) (h0 : 0 ≤ t)
    (htL : t < (Lq : Int)) (hP : (P.length : Int) = t) :
    TCV name q0 Ln Lq fn (bv32 (retC (P ++ [0], true))) (put q0 (P ++ [0]) fq) 28 rv ln t m p b15 b31 (put q0 P fq) := by
  unfold TCV; refine goC 28 rfl rfl rfl ?_; vrunV FatC_subst
  exact jC (v31 name q0 Ln Lq fn fq P _ _ _ _ _ _ _ h0 htL hP) rfl rfl

/-- Block 16: `len > 63` returns -1 (block 17, the premise Hbig: the spec says -1 here, with nothing more written); else block
  18 stores the length byte at t and enters the copy loop at (t + 1, p := m), the premise H19. -/
theorem v16 (Out : List Nat) (Ok : Bool) (P : List Nat) (rv : BitVec 32) (C : Nat) (t m p : Int) (b15 b31 : Bool)
    (ht0 : 0 ≤ t) (htL : t < (Lq : Int)) (hP : (P.length : Int) = t) (hC64 : C < 2 ^ 64)
    (Hbig : 63 < C → Out = P ∧ Ok = false)
    (H19 : C ≤ 63 → TCV name q0 Ln Lq fn (bv32 (retC (Out, Ok))) (put q0 Out fq) 19 rv (BitVec.ofNat 64 C) (t + 1) m m
      b15 b31 (put q0 (P ++ [(BitVec.setWidth 8 (BitVec.ofNat 64 C)).toNat]) fq)) :
    TCV name q0 Ln Lq fn (bv32 (retC (Out, Ok))) (put q0 Out fq) 16 rv (BitVec.ofNat 64 C) t m p b15 b31 (put q0 P fq) := by
  unfold TCV; refine goC 16 rfl rfl rfl ?_; vrunV FatC_subst
  refine ite_cases rfl rfl (fun hc => ?_) (fun hc => ?_)
  · obtain ⟨h1, h2⟩ := Hbig (of_decide_eq_true ((rd63 (by clear hC64; omega)).symm.trans hc))
    subst Out; subst Ok
    exact jC (v17 name q0 Ln Lq fn fq P _ _ _ _ _ _ _) rfl rfl
  · have H := H19 (Nat.le_of_not_lt (of_decide_eq_false ((rd63 hC64).symm.trans hc)))
    unfold TCV at H
    rw [put_snoc q0 P fq _ hP] at H
    refine goC 18 rfl rfl rfl ?_; vrunV FatC_subst
    exact jC H rfl rfl

/-- CX3, the OUTER loop at block 4 by strong induction on z − m: q0 holds P (|P| = t), and P followed by the spec from m is
  Out, returning Ok. Each label runs c8V (its count) and c19V (its copy) once; block 27 ends the name (the final zero) or moves
  to the next label at p + 1. -/
theorem o4V (Out : List Nat) (Ok : Bool) (rv : BitVec 32) (z : Int) (hzL : z < (Ln : Int))
    (hz0 : BitVec.ofInt 8 (fn (name + z)) = 0) (hnz : NoZ name fn z) (hz64 : z < 2 ^ 64)
    (hroom : z + 2 ≤ (Lq : Int)) :
    ∀ (k : Nat) (ln : BitVec 64) (t m p : Int) (b15 b31 : Bool) (P : List Nat), k = (z - m).toNat → 0 ≤ t → t ≤ m →
      m ≤ z → (P.length : Int) = t → P ++ (encW (bsR name fn z m)).1 = Out → (encW (bsR name fn z m)).2 = Ok →
      TCV name q0 Ln Lq fn (bv32 (retC (Out, Ok))) (put q0 Out fq) 4 rv ln t m p b15 b31 (put q0 P fq) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro ln t m p b15 b31 P hk ht0 htm hmz hP hOut hOk
    have hm : 0 ≤ m := by omega
    have hmL : m < (Ln : Int) := by omega
    have htL : t < (Lq : Int) := by omega
    unfold TCV; refine goC 4 rfl rfl rfl ?_; vrunV FatC_subst
    refine ite_cases rfl rfl (fun hc => ?_) (fun hc => ?_)
    · have hb : BitVec.ofInt 8 (fn (name + m)) ≠ 0 := not_dec_true hc
      have hmz' : m < z := by
        rcases Int.lt_or_eq_of_le hmz with h | h
        · exact h
        · exfalso; rw [h] at hb; exact hb hz0
      have hr := bsR_succ name fn z m hmz'
      refine goC 5 rfl rfl rfl ?_; vrunV FatC_subst
      refine ite_cases rfl rfl (fun hc5 => ?_) (fun hc5 => ?_)
      · -- a '.' where a label starts: -1, nothing more written (block 6)
        have h46 : byt name fn m = 46 := of_decide_eq_true ((rd_dot _).symm.trans hc5)
        have hE : encW (bsR name fn z m) = ([], false) := by rw [hr, h46]; simp [encW]
        rw [hE] at hOut hOk
        dsimp only at hOut hOk
        simp only [List.append_nil] at hOut
        subst hOut; subst hOk
        exact jC (v6 name q0 Ln Lq fn fq P _ _ _ _ _ _ _) rfl rfl
      · -- a label: block 7 (len := 0, p := name), the count (c8V), the test (v16), the copy (c19V)
        have h46 : byt name fn m ≠ 46 := of_decide_eq_false ((rd_dot _).symm.trans hc5)
        have hE : encW (bsR name fn z m) = if 63 < (lab (bsR name fn z m)).1.length then ([], false)
            else ((lab (bsR name fn z m)).1.length :: (lab (bsR name fn z m)).1 ++
              (encW ((lab (bsR name fn z m)).2.drop 1)).1, (encW ((lab (bsR name fn z m)).2.drop 1)).2) := by
          rw [hr]; simp only [encW, if_neg h46]
        have hC64 : (lab (bsR name fn z m)).1.length < 2 ^ 64 := by
          have h1 := labR_le name fn z m
          have h2 : z < 18446744073709551616 := hz64
          show _ < 18446744073709551616
          omega
        refine goC 7 rfl rfl rfl ?_; vrunV FatC_subst
        refine jC (c8V name q0 Ln Lq fn (bv32 (retC (Out, Ok))) (put q0 Out fq) rv t m b31 (put q0 P fq) z hzL hz0 hnz
          (lab (bsR name fn z m)).1.length (lab (bsR name fn z m)).2 ?_ _ _ 0 m b15 rfl hm (Int.le_refl m) hmz
          (by rfl) (Nat.zero_add _) rfl) rfl rfl
        -- block 16 at the label's end
        intro p' b15' _ _ _
        refine v16 name q0 Ln Lq fn fq Out Ok P rv _ t m p' b15' b31 ht0 htL hP hC64 ?_ ?_
        · intro h63
          have h1 := hOut
          have h2 := hOk
          rw [hE, if_pos h63] at h1 h2
          exact ⟨by simpa using h1.symm, by simpa using h2.symm⟩
        · intro hle
          refine c19V name q0 Ln Lq fn (bv32 (retC (Out, Ok))) (put q0 Out fq) rv
            (BitVec.ofNat 64 (lab (bsR name fn z m)).1.length) m b15' hm z hzL hz0 hnz hroom fq
            (P ++ [(BitVec.setWidth 8 (BitVec.ofNat 64 (lab (bsR name fn z m)).1.length)).toNat] ++
              (lab (bsR name fn z m)).1)
            (lab (bsR name fn z m)).2 ?_ _ (t + 1) m b31
            (P ++ [(BitVec.setWidth 8 (BitVec.ofNat 64 (lab (bsR name fn z m)).1.length)).toNat]) rfl
            (Int.le_refl m) hmz (by omega) (by omega) (by simp; omega) rfl rfl
          -- block 27 at the copy's end p'' (bsR p'' is the rest), q0 holding the label
          intro t'' p'' b31'' hWt hRp'' ht0'' htp'' hmp'' hpz''
          have hp'' : 0 ≤ p'' := by omega
          have hpL : p'' < (Ln : Int) := by omega
          have hle' : ¬ 63 < (lab (bsR name fn z m)).1.length := by omega
          unfold TCV; refine goC 27 rfl rfl rfl ?_; vrunV FatC_subst
          refine ite_cases rfl rfl (fun hc27 => ?_) (fun hc27 => ?_)
          · -- *p ≠ 0: p'' < z, the rest is that byte (its '.') and bsR (p'' + 1): block 29, then the next label
            have hb27 : BitVec.ofInt 8 (fn (name + p'')) ≠ 0 := not_dec_true hc27
            have hpz3 : p'' < z := by
              rcases Int.lt_or_eq_of_le hpz'' with h | h
              · exact h
              · exfalso; rw [h] at hb27; exact hb27 hz0
            have hRd : (lab (bsR name fn z m)).2.drop 1 = bsR name fn z (p'' + 1) := by
              rw [← hRp'', bsR_succ name fn z p'' hpz3]; rfl
            refine goC 29 rfl rfl rfl ?_; vrunV FatC_subst
            refine jC (ih _ (by omega) _ t'' (p'' + 1) p'' b15' b31''
              (P ++ [(BitVec.setWidth 8 (BitVec.ofNat 64 (lab (bsR name fn z m)).1.length)).toNat] ++
                (lab (bsR name fn z m)).1) rfl ht0'' htp'' (by omega) hWt ?_ ?_) rfl rfl
            · have h1 := hOut
              rw [hE, if_neg hle', hRd] at h1
              rw [lenbyte hle]
              simpa using h1
            · have h2 := hOk
              rw [hE, if_neg hle', hRd] at h2
              simpa using h2
          · -- *p = 0: p'' = z, the rest is empty: the final zero (blocks 28, 31)
            have hz27 : BitVec.ofInt 8 (fn (name + p'')) = 0 := dec_false hc27
            have hpe : p'' = z := by
              rcases Int.lt_or_eq_of_le hpz'' with h | h
              · exact absurd hz27 (hnz p'' hp'' h)
              · exact h
            have hR0 : (lab (bsR name fn z m)).2 = [] := by rw [← hRp'', hpe, bsR_end]
            have h1 := hOut
            have h2 := hOk
            rw [hE, if_neg hle', hR0] at h1 h2
            have hOut' : Out = P ++ [(BitVec.setWidth 8 (BitVec.ofNat 64 (lab (bsR name fn z m)).1.length)).toNat] ++
                (lab (bsR name fn z m)).1 ++ [0] := by
              rw [lenbyte hle]
              simpa [encW] using h1.symm
            have hOk' : Ok = true := by simpa [encW] using h2.symm
            subst hOut'; subst hOk'
            exact jC (v28 name q0 Ln Lq fn fq _ _ _ t'' m p'' b15' b31'' ht0'' (by omega) hWt) rfl rfl
    · -- *name = 0: m = z by NoZ, the name is done: the final zero (blocks 30, 31)
      have hz : BitVec.ofInt 8 (fn (name + m)) = 0 := dec_false hc
      have hme : m = z := by
        rcases Int.lt_or_eq_of_le hmz with h | h
        · exact absurd hz (hnz m hm h)
        · exact h
      have hE0 : encW (bsR name fn z m) = ([0], true) := by rw [hme, bsR_end]; simp [encW]
      rw [hE0] at hOut hOk
      dsimp only at hOut hOk
      subst hOut; subst hOk
      exact jC (v30 name q0 Ln Lq fn fq P _ _ _ _ _ _ _ ht0 htL hP) rfl rfl

/-- Blocks 0–3, D4: name[0] = '.' with name[1] = 0 is the root (name.addr := 1); otherwise the outer loop from 0. Either way
  the outer loop's input is enc's. -/
theorem v0V (z : Int) (hz : 0 ≤ z) (hzL : z < (Ln : Int)) (hz0 : BitVec.ofInt 8 (fn (name + z)) = 0)
    (hnz : NoZ name fn z) (hz64 : z < 2 ^ 64) (hroom : z + 2 ≤ (Lq : Int)) (rv : BitVec 32) (ln : BitVec 64) :
    TCV name q0 Ln Lq fn (bv32 (retC (enc (bsR name fn z 0)))) (put q0 (enc (bsR name fn z 0)).1 fq) 0 rv ln 0 0 0
      false false (put q0 [] fq) := by
  have h0L : (0 : Int) < Ln := by omega
  have Hm : ∀ (m : Int) (rv' : BitVec 32) (ln' : BitVec 64) (b15 b31 : Bool), 0 ≤ m → m ≤ z →
      encW (bsR name fn z m) = enc (bsR name fn z 0) →
      TCV name q0 Ln Lq fn (bv32 (retC (enc (bsR name fn z 0)))) (put q0 (enc (bsR name fn z 0)).1 fq) 4 rv' ln' 0 m 0
        b15 b31 (put q0 [] fq) := fun m rv' ln' b15 b31 hm hmz he =>
    o4V name q0 Ln Lq fn fq (enc (bsR name fn z 0)).1 (enc (bsR name fn z 0)).2 rv' z hzL hz0 hnz hz64 hroom _ ln' 0 m 0
      b15 b31 [] rfl (Int.le_refl 0) hm hmz rfl (by simp [he]) (by simp [he])
  unfold TCV; refine goC 0 rfl rfl rfl ?_; vrunV FatC_subst
  refine ite_cases rfl rfl (fun hc => ?_) (fun hc => ?_)
  · -- name[0] = '.', so name[0] is not the zero and 1 ≤ z
    have h46 : byt name fn 0 = 46 := of_decide_eq_true ((rd_dot _).symm.trans hc)
    have hz1 : 1 ≤ z := by
      rcases Int.lt_or_eq_of_le hz with h | h
      · omega
      · exfalso; subst h
        have h00 : byt name fn 0 = 0 := by unfold byt; rw [hz0]; rfl
        omega
    have h1L : (1 : Int) < Ln := by omega
    refine goC 1 rfl rfl rfl ?_; vrunV FatC_subst
    refine ite_cases rfl rfl (fun hc1 => ?_) (fun hc1 => ?_)
    · -- name[1] = 0: z = 1, the name is ".", the root: name.addr := 1
      have hb1 : BitVec.ofInt 8 (fn (name + 1)) = 0 := sext8_eq (of_decide_eq_true hc1)
      have hz1' : z = 1 := by
        rcases Int.lt_or_eq_of_le hz1 with h | h
        · exact absurd hb1 (hnz 1 (by omega) h)
        · exact h.symm
      subst hz1'
      have hs : bsR name fn 1 0 = [46] := by
        rw [bsR_succ name fn 1 0 (by omega), h46]; rfl
      refine goC 2 rfl rfl rfl ?_; vrunV FatC_subst
      refine goC 3 rfl rfl rfl ?_; vrunV FatC_subst
      exact jC (Hm 1 _ _ false false (by omega) (Int.le_refl 1) (by rw [hs, bsR_end]; simp [enc])) rfl rfl
    · -- name[1] ≠ 0: z ≥ 2, the name is not "."
      have hb1 : BitVec.ofInt 8 (fn (name + 1)) ≠ 0 := sext8_ne (of_decide_eq_false hc1)
      have hz2 : 2 ≤ z := by
        rcases Int.lt_or_eq_of_le hz1 with h | h
        · omega
        · exfalso; rw [← h] at hz0; exact hb1 hz0
      have hne : bsR name fn z 0 ≠ [46] := by
        intro h
        rw [bsR_succ name fn z 0 (by omega), bsR_succ name fn z (0 + 1) (by omega)] at h
        simp at h
      refine goC 3 rfl rfl rfl ?_; vrunV FatC_subst
      exact jC (Hm 0 _ _ false false (Int.le_refl 0) hz (by unfold enc; rw [if_neg hne])) rfl rfl
  · -- name[0] ≠ '.': the name is not "."
    have h46 : byt name fn 0 ≠ 46 := of_decide_eq_false ((rd_dot _).symm.trans hc)
    have hne : bsR name fn z 0 ≠ [46] := by
      intro h
      rcases Int.lt_or_eq_of_le hz with hz' | hz'
      · rw [bsR_succ name fn z 0 hz'] at h
        simp at h
        exact h46 h.1
      · rw [← hz', bsR_end] at h
        simp at h
    refine goC 3 rfl rfl rfl ?_; vrunV FatC_subst
    exact jC (Hm 0 _ _ false false (Int.le_refl 0) hz (by unfold enc; rw [if_neg hne])) rfl rfl

end

/-- CX1: p2's writer's VALUE at L2 over T's `--movechk` term. From name's FIRST zero at z (NoZ), z < 2^64 and safety's room of
  z + 2, the run returns retC (enc s) and leaves q0 holding (enc s).1 (fq beyond it), name unchanged, where s is name's bytes
  before z: the RFC 1035 labels with escapes applied and the root, or -1 at an empty label or one over 63 bytes. -/
theorem cares_fixed_value (q0 name z : Int) (Lq Ln : Nat) (fq fn : Int → Int)
    (hz0 : 0 ≤ z) (hzL : z < (Ln : Int)) (hzero : BitVec.ofInt 8 (fn (name + z)) = 0) (hnz : NoZ name fn z)
    (hz64 : z < 2 ^ 64) (hroom : z + 2 ≤ (Lq : Int)) :
    Triple (RegionAt name Ln fn ∗ RegionAt q0 Lq fq) (eCaresFixed q0 name)
      (PostV name q0 Ln Lq fn (bv32 (retC (enc (bsR name fn z 0)))) (put q0 (enc (bsR name fn z 0)).1 fq)) := by
  have H := v0V name q0 Ln Lq fn fq z hz0 hzL hzero hnz hz64 hroom (BitVec.ofNat 32 0) (BitVec.ofNat 64 0)
  unfold TCV at H
  rw [put_nil] at H
  rw [eCaresFixed_eq]
  exact jC H rfl rfl

end Brownfield.CS

#print axioms Brownfield.CS.o4V
#print axioms Brownfield.CS.cares_fixed_value
