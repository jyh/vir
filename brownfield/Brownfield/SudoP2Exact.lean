/-
  row 1071 (PREDICTIONS-SUDO-P2-EXACT): THE EXACT DOMAIN OF THE FIXED LOOP of sudo 1.9.5p2, `unescape_packed` in object-SUDO/unescape_packed_fixed.c, over T's unmodified `--movechk` term (`eUnescPacked`, row 552's).
  `from` is any Lf cells, `user_args` any Lu cells, `size` any number (D as a word), k any number that is not 0 as a word.
  - Part 1: the loop as steps "from the next block to this one", for any post. The texts are row 552's (GreenUnescD6V1, GreenUnescD6V2); the bounds are about the cells, and each test of the room is one step with a premise for either side.
  - Part 2: four doors (blocks 3, 5, 12, 15) up to a refused load; `faultise` over the steps and the doors.
  - Part 3: two inductions over the cells of `from`: the runs that return, `user_args` or NULL, and the runs that reach a door.
  - Part 4: the claims, as sentences about runs; row 552's theorem and the size that sudo's caller computes. Part 5: the old loop and the fixed one on one store. Part 6: closed instances.
-/
import Brownfield.SudoP1Exact
import Brownfield.SudoP2Spec

namespace Brownfield.SP2
open VIRC VIRL1 VIRL2
open Brownfield.SL (not_dec_true sext8_ne sext8_eq)
open Brownfield.SU (PostV unesc bsR bsR_succ bsR_end byt isSp isSp_t isSp_f1 isSp_f2 put put_snoc put_nil rd_bs rd_sp rd_ge9 rd_le13 dec_false vT vF bv room_ge room_lt)
open Brownfield.SD (NoZr Seg joinS put_last sD FatD FatD_subst goD goRD jD d18F d18T eUnescPacked eUnescPacked_eq vOfP hOfP)
open Brownfield.TH (TripleH)
open Brownfield.TF (TripleF LoadOut loadOut_faults pre_conseqF)
open Brownfield.SP1 (NoBug p1Out p1Out_count byt_zero endOf join_clean wrong_text load_outLF load_outRF Behind2 stuck_unique put_at dropLast_mid k_ne eUnescPackedP1 p1_runs p1_safe_iff)

/-! ## 1. The steps -/

/-- The triple from block n's entry over the fixed loop's term, with user_args's contents g, for any post Q (row 552's `TVd` has its post fixed). -/
def TR (fr ua : Int) (Lf Lu : Nat) (ff : Int → Int) (Q : Atom₂ → Assn) (n : Nat) (sz kk sa ka : BitVec 64) (t o r : Int) (fl : Bool) (g : Int → Int) : Prop :=
  Triple (RegionAt fr Lf ff ∗ RegionAt ua Lu g) (.app FatD (sD n sz kk sa ka t o r ua fr fl)) Q

section
variable {fr ua : Int} {Lf Lu : Nat} {ff : Int → Int} {Q : Atom₂ → Assn} {sz kk sa ka : BitVec 64} {t o r : Int} {fl : Bool} {g fu : Int → Int} {P : List Nat}

/-- 3: the NUL ends the argument. -/
theorem s3_13 (ho : 0 ≤ o) (hoL : o < Lf) (h0 : byt fr ff o = 0) (H : TR fr ua Lf Lu ff Q 13 sz kk sa ka t o r fl g) : TR fr ua Lf Lu ff Q 3 sz kk sa ka t o r fl g := by
  unfold TR at *; refine goD 3 rfl rfl rfl ?_; vrunV FatD_subst
  refine ite_cases rfl rfl (fun hc => absurd (byt_zero.1 h0) (not_dec_true hc)) (fun _ => ?_)
  exact jD H rfl rfl

/-- 3: any other byte. -/
theorem s3_4 (ho : 0 ≤ o) (hoL : o < Lf) (h0 : byt fr ff o ≠ 0) (H : TR fr ua Lf Lu ff Q 4 sz kk sa ka t o r fl g) : TR fr ua Lf Lu ff Q 3 sz kk sa ka t o r fl g := by
  unfold TR at *; refine goD 3 rfl rfl rfl ?_; vrunV FatD_subst
  refine ite_cases rfl rfl (fun _ => ?_) (fun hc => absurd (byt_zero.2 (dec_false hc)) h0)
  exact jD H rfl rfl

/-- 4: a backslash. -/
theorem s4_5 (ho : 0 ≤ o) (hoL : o < Lf) (h9 : byt fr ff o = 92) (H : TR fr ua Lf Lu ff Q 5 sz kk sa ka t o r fl g) : TR fr ua Lf Lu ff Q 4 sz kk sa ka t o r fl g := by
  unfold TR at *; refine goD 4 rfl rfl rfl ?_; vrunV FatD_subst
  refine ite_cases rfl rfl (fun _ => ?_) (fun hc => ?_)
  · exact jD H rfl rfl
  · exfalso
    try simp only [Int.add_zero] at hc
    have hne : byt fr ff o ≠ 92 := of_decide_eq_false ((rd_bs (BitVec.ofInt 8 (ff (fr + o)))).symm.trans hc)
    exact hne h9

/-- 4: no backslash. -/
theorem s4_10 (ho : 0 ≤ o) (hoL : o < Lf) (h9 : byt fr ff o ≠ 92) (H : TR fr ua Lf Lu ff Q 10 sz kk sa ka t o r fl g) : TR fr ua Lf Lu ff Q 4 sz kk sa ka t o r fl g := by
  unfold TR at *; refine goD 4 rfl rfl rfl ?_; vrunV FatD_subst
  refine ite_cases rfl rfl (fun hc => ?_) (fun _ => ?_)
  · exfalso
    try simp only [Int.add_zero] at hc
    have he : byt fr ff o = 92 := of_decide_eq_true ((rd_bs (BitVec.ofInt 8 (ff (fr + o)))).symm.trans hc)
    exact h9 he
  · exact jD H rfl rfl

/-- 5, THE FIX: a NUL behind the backslash, which is kept. -/
theorem s5_10 (ho : 0 ≤ o) (ho1 : o + 1 < Lf) (h1 : byt fr ff (o + 1) = 0) (H : TR fr ua Lf Lu ff Q 10 sz kk sa ka t o r fl g) : TR fr ua Lf Lu ff Q 5 sz kk sa ka t o r fl g := by
  unfold TR at *; refine goD 5 rfl rfl rfl ?_; vrunV FatD_subst
  refine ite_cases rfl rfl (fun hc => absurd (byt_zero.1 h1) (sext8_ne (not_dec_true hc))) (fun _ => ?_)
  exact jD H rfl rfl

/-- 5: any other byte behind the backslash. -/
theorem s5_6 (ho : 0 ≤ o) (ho1 : o + 1 < Lf) (h1 : byt fr ff (o + 1) ≠ 0) (H : TR fr ua Lf Lu ff Q 6 sz kk sa ka t o r fl g) : TR fr ua Lf Lu ff Q 5 sz kk sa ka t o r fl g := by
  unfold TR at *; refine goD 5 rfl rfl rfl ?_; vrunV FatD_subst
  refine ite_cases rfl rfl (fun _ => ?_) (fun hc => absurd (byt_zero.2 (sext8_eq (dec_false hc))) h1)
  exact jD H rfl rfl

/-- 6, 7, 8: a space behind the backslash, which is kept. -/
theorem s6_10 (ho : 0 ≤ o) (ho1 : o + 1 < Lf) (hs : isSp (byt fr ff (o + 1)) = true) (H : TR fr ua Lf Lu ff Q 10 sz kk sa ka t o r fl g) : TR fr ua Lf Lu ff Q 6 sz kk sa ka t o r fl g := by
  unfold TR at *; refine goD 6 rfl rfl rfl ?_; vrunV FatD_subst
  refine ite_cases rfl rfl (fun _ => ?_) (fun hc4 => ?_)
  · exact jD H rfl rfl
  · have h32 : byt fr ff (o + 1) ≠ 32 := of_decide_eq_false ((rd_sp _).symm.trans hc4)
    refine goD 7 rfl rfl rfl ?_; vrunV FatD_subst
    refine ite_cases rfl rfl (fun hc5 => ?_) (fun hc5 => ?_)
    · refine goD 8 rfl rfl rfl ?_; vrunV FatD_subst
      refine ite_cases rfl rfl (fun _ => ?_) (fun hc6 => ?_)
      · exact jD H rfl rfl
      · have h13 : ¬ byt fr ff (o + 1) ≤ 13 := of_decide_eq_false ((rd_le13 _).symm.trans hc6)
        rw [isSp_f2 h32 (by omega)] at hs
        cases hs
    · have h9 : ¬ 9 ≤ byt fr ff (o + 1) := of_decide_eq_false ((rd_ge9 _).symm.trans hc5)
      rw [isSp_f1 h32 (by omega)] at hs
      cases hs

/-- 6, 7, 8: a byte that is no space: the backslash is passed over. -/
theorem s6_9 (ho : 0 ≤ o) (ho1 : o + 1 < Lf) (hs : isSp (byt fr ff (o + 1)) = false) (H : TR fr ua Lf Lu ff Q 9 sz kk sa ka t o r fl g) : TR fr ua Lf Lu ff Q 6 sz kk sa ka t o r fl g := by
  unfold TR at *; refine goD 6 rfl rfl rfl ?_; vrunV FatD_subst
  refine ite_cases rfl rfl (fun hc4 => ?_) (fun hc4 => ?_)
  · have h32 : byt fr ff (o + 1) = 32 := of_decide_eq_true ((rd_sp _).symm.trans hc4)
    rw [h32] at hs
    exact absurd hs (by decide)
  · refine goD 7 rfl rfl rfl ?_; vrunV FatD_subst
    refine ite_cases rfl rfl (fun hc5 => ?_) (fun hc5 => ?_)
    · have h9 : 9 ≤ byt fr ff (o + 1) := of_decide_eq_true ((rd_ge9 _).symm.trans hc5)
      refine goD 8 rfl rfl rfl ?_; vrunV FatD_subst
      refine ite_cases rfl rfl (fun hc6 => ?_) (fun _ => ?_)
      · have h13 : byt fr ff (o + 1) ≤ 13 := of_decide_eq_true ((rd_le13 _).symm.trans hc6)
        rw [isSp_t h9 h13] at hs
        cases hs
      · exact jD H rfl rfl
    · exact jD H rfl rfl

/-- 9: `from++` past the backslash. -/
theorem s9_10 (ho : 0 ≤ o) (hoL : o < Lf) (H : TR fr ua Lf Lu ff Q 10 sz kk sa ka t (o + 1) r fl g) : TR fr ua Lf Lu ff Q 9 sz kk sa ka t o r fl g := by
  unfold TR at *; refine goD 9 rfl rfl rfl ?_; vrunV FatD_subst
  exact jD H rfl rfl

/-- 10, 11: the test of the room for a byte: where t = D the flag of NULL is set and the run is at the return; else the byte is to be written. -/
theorem s10 (h0 : 0 ≤ t) (ht : t ≤ sa.toNat) (HF : t = sa.toNat → TR fr ua Lf Lu ff Q 18 sz kk sa ka t o r true g)
    (HR : t < sa.toNat → TR fr ua Lf Lu ff Q 12 sz kk sa ka t o r fl g) : TR fr ua Lf Lu ff Q 10 sz kk sa ka t o r fl g := by
  unfold TR at *; refine goD 10 rfl rfl rfl ?_; vrunV FatD_subst
  refine ite_cases rfl rfl (fun hc => ?_) (fun hc => ?_)
  · have e := room_ge h0 ht hc
    refine goD 11 rfl rfl rfl ?_; vrunV FatD_subst
    exact jD (HF e) rfl rfl
  · exact jD (HR (room_lt h0 ht hc)) rfl rfl

/-- 12: the byte at o is written at t, where there is a cell for it. -/
theorem s12_3 (h0 : 0 ≤ t) (htl : t < Lu) (ho : 0 ≤ o) (hoL : o < Lf) (hP : (P.length : Int) = t)
    (H : TR fr ua Lf Lu ff Q 3 sz kk sa ka (t + 1) (o + 1) r fl (put ua (P ++ [byt fr ff o]) fu)) : TR fr ua Lf Lu ff Q 12 sz kk sa ka t o r fl (put ua P fu) := by
  unfold TR; refine goD 12 rfl rfl rfl ?_; vrunV FatD_subst
  unfold TR at H
  rw [put_snoc ua P fu (byt fr ff o) hP] at H
  exact jD H rfl rfl

/-- 13, 14: the test of the room for the space. -/
theorem s13 (h0 : 0 ≤ t) (ht : t ≤ sa.toNat) (HF : t = sa.toNat → TR fr ua Lf Lu ff Q 18 sz kk sa ka t o r true g)
    (HR : t < sa.toNat → TR fr ua Lf Lu ff Q 15 sz kk sa ka t o r fl g) : TR fr ua Lf Lu ff Q 13 sz kk sa ka t o r fl g := by
  unfold TR at *; refine goD 13 rfl rfl rfl ?_; vrunV FatD_subst
  refine ite_cases rfl rfl (fun hc => ?_) (fun hc => ?_)
  · have e := room_ge h0 ht hc
    refine goD 14 rfl rfl rfl ?_; vrunV FatD_subst
    exact jD (HF e) rfl rfl
  · exact jD (HR (room_lt h0 ht hc)) rfl rfl

/-- 15, 16: the space is written at t, where there is a cell for it, and one argument less is to be read. -/
theorem s15_1 (h0 : 0 ≤ t) (htl : t < Lu) (ho : 0 ≤ o) (hoL : o < Lf) (hP : (P.length : Int) = t)
    (H : TR fr ua Lf Lu ff Q 1 sz kk sa (ka + BitVec.ofNat 64 18446744073709551615) (t + 1) (o + 1) r fl (put ua (P ++ [32]) fu)) :
    TR fr ua Lf Lu ff Q 15 sz kk sa ka t o r fl (put ua P fu) := by
  unfold TR; refine goD 15 rfl rfl rfl ?_; vrunV FatD_subst
  refine goD 16 rfl rfl rfl ?_; vrunV FatD_subst
  unfold TR at H
  rw [put_snoc ua P fu 32 hP] at H
  exact jD H rfl rfl

/-- 1, 2: an argument is left to read. -/
theorem s1_3 {n : Nat} (hj : ka.toNat = n + 1) (H : TR fr ua Lf Lu ff Q 3 sz kk sa ka t o r fl g) : TR fr ua Lf Lu ff Q 1 sz kk sa ka t o r fl g := by
  unfold TR at *; refine goD 1 rfl rfl rfl ?_; vrunV FatD_subst
  refine goD 2 rfl rfl rfl ?_; vrunV FatD_subst
  exact jD H rfl rfl

/-- 1: none is left. -/
theorem s1_17 (hj : ka.toNat = 0) (H : TR fr ua Lf Lu ff Q 17 sz kk sa ka t o r fl g) : TR fr ua Lf Lu ff Q 1 sz kk sa ka t o r fl g := by
  unfold TR at *; refine goD 1 rfl rfl rfl ?_; vrunV FatD_subst
  exact jD H rfl rfl

/-- 17: `*--to = '\0'` over the last byte written, and the return of `user_args`. -/
theorem s17 (hS : (P.length : Int) = t) (h1 : 1 ≤ t) (ht : t ≤ Lu) :
    TR fr ua Lf Lu ff (PostV fr ua Lf Lu ff vT (put ua (P.dropLast ++ [0]) fu)) 17 sz kk sa ka t o r fl (put ua P fu) := by
  unfold TR; refine goD 17 rfl rfl rfl ?_
  have hput := put_last ua P fu hS h1
  by_cases ht1 : t = 1
  · subst ht1; vrunV FatD_subst
    refine jD (pre_conseq (fun σ h => ?_) (d18T (put ua (P.dropLast ++ [0]) fu) sz kk sa ka _ o)) rfl rfl
    obtain ⟨σ1, σ2, hd, he, h1', h2⟩ := h
    refine ⟨σ1, σ2, hd, he, h1', ?_⟩
    rw [hput]
    convert h2 using 1 <;> (funext a; simp only [Function.update_apply]; try (split_ifs <;> first | rfl | omega))
  · vrunV FatD_subst
    refine jD (pre_conseq (fun σ h => ?_) (d18T (put ua (P.dropLast ++ [0]) fu) sz kk sa ka _ o)) rfl rfl
    obtain ⟨σ1, σ2, hd, he, h1', h2⟩ := h
    refine ⟨σ1, σ2, hd, he, h1', ?_⟩
    rw [hput]
    convert h2 using 1 <;> (funext a; simp only [Function.update_apply]; try (split_ifs <;> first | rfl | omega))

/-- 0: `size.addr := size`, `k.addr := k`, `to := user_args`. -/
theorem s0_1 (H : TR fr ua Lf Lu ff Q 1 sz kk sz kk 0 0 0 false g) : TR fr ua Lf Lu ff Q 0 sz kk sa ka t o r fl g := by
  unfold TR at *; refine goD 0 rfl rfl rfl ?_; vrunV FatD_subst
  exact jD H rfl rfl

/-- The call, up to the inner loop's header. -/
theorem e0 {size k : Int} {n : Nat} (hk : (BitVec.ofInt 64 k).toNat = n + 1)
    (H : TR fr ua Lf Lu ff Q 3 (BitVec.ofInt 64 size) (BitVec.ofInt 64 k) (BitVec.ofInt 64 size) (BitVec.ofInt 64 k) 0 0 0 false g) :
    Triple (RegionAt fr Lf ff ∗ RegionAt ua Lu g) (eUnescPacked ua size fr k) Q := by
  rw [eUnescPacked_eq]
  vrunV FatD_subst
  have H0 := fun (sa ka : BitVec 64) (t o r : Int) (fl : Bool) => s0_1 (sa := sa) (ka := ka) (t := t) (o := o) (r := r) (fl := fl) (s1_3 hk H)
  exact jD (H0 _ _ _ _ _ _) rfl rfl

end

/-! ## 2. The refused loads -/

section
variable (fr ua : Int) (Lf Lu : Nat) (ff : Int → Int) (Q : Atom₂ → Assn) (sz kk sa ka : BitVec 64) (t o r : Int) (fl : Bool) (g : Int → Int)

/-- Block 3 up to its load: `while (*from)`. -/
theorem door3 : ∃ (as : List Atom₂) (τ : Ty₂) (e : Tm₂), Atom.evalL as = some [.const (.cap fr), .const (.int o)] ∧
    (Triple (RegionAt fr Lf ff ∗ RegionAt ua Lu g) (.letOp .load as τ e) Q → TR fr ua Lf Lu ff Q 3 sz kk sa ka t o r fl g) := by
  apply Exists.intro; apply Exists.intro; apply Exists.intro
  refine And.intro (b := _) ?ev fun H => ?run
  case run => unfold TR; refine goD 3 rfl rfl rfl ?_; vrunV FatD_subst; exact H
  case ev => rfl

/-- Block 5 up to its load: `from[1] != '\0'`, before any look at the room. -/
theorem door5 : ∃ (as : List Atom₂) (τ : Ty₂) (e : Tm₂), Atom.evalL as = some [.const (.cap fr), .const (.int (o + 1))] ∧
    (Triple (RegionAt fr Lf ff ∗ RegionAt ua Lu g) (.letOp .load as τ e) Q → TR fr ua Lf Lu ff Q 5 sz kk sa ka t o r fl g) := by
  apply Exists.intro; apply Exists.intro; apply Exists.intro
  refine And.intro (b := _) ?ev fun H => ?run
  case run => unfold TR; refine goD 5 rfl rfl rfl ?_; vrunV FatD_subst; exact H
  case ev => rfl

/-- Block 12 up to T's probe for `to++`, which asks for the cell that the C is about to write. -/
theorem door12 (h0 : 0 ≤ t) (ho : 0 ≤ o) (hoL : o < Lf) : ∃ (as : List Atom₂) (τ : Ty₂) (e : Tm₂), Atom.evalL as = some [.const (.cap ua), .const (.int (t + 1 - 1))] ∧
    (Triple (RegionAt fr Lf ff ∗ RegionAt ua Lu g) (.letOp .load as τ e) Q → TR fr ua Lf Lu ff Q 12 sz kk sa ka t o r fl g) := by
  apply Exists.intro; apply Exists.intro; apply Exists.intro
  refine And.intro (b := _) ?ev fun H => ?run
  case run => unfold TR; refine goD 12 rfl rfl rfl ?_; vrunV FatD_subst; exact H
  case ev => rfl

/-- Block 15 up to the same probe, for the space. -/
theorem door15 (h0 : 0 ≤ t) : ∃ (as : List Atom₂) (τ : Ty₂) (e : Tm₂), Atom.evalL as = some [.const (.cap ua), .const (.int (t + 1 - 1))] ∧
    (Triple (RegionAt fr Lf ff ∗ RegionAt ua Lu g) (.letOp .load as τ e) Q → TR fr ua Lf Lu ff Q 15 sz kk sa ka t o r fl g) := by
  apply Exists.intro; apply Exists.intro; apply Exists.intro
  refine And.intro (b := _) ?ev fun H => ?run
  case run => unfold TR; refine goD 15 rfl rfl rfl ?_; vrunV FatD_subst; exact H
  case ev => rfl

end

faultise s3_13 s3_4 s4_5 s4_10 s5_10 s5_6 s6_10 s6_9 s9_10 s10 s12_3 s13 s15_1 s1_3 s0_1 e0
faultise door3 door5 door12 door15

section
variable {fr ua : Int} {Lf Lu : Nat} {ff : Int → Int} {sz kk sa ka : BitVec 64} {t o r : Int} {fl : Bool} {g : Int → Int}

theorem out3 (h : o = Lf) : TR.flt fr ua Lf Lu ff (Behind2 fr ua Lf Lu ff) 3 sz kk sa ka t o r fl g := by
  obtain ⟨as, τ, e, h1, h2⟩ := door3.flt fr ua Lf Lu ff (Behind2 fr ua Lf Lu ff) sz kk sa ka t o r fl g
  exact h2 (load_outLF h1 (by omega) fun σ hσ => ⟨Or.inl (by rw [h]), g, hσ⟩)

theorem out5 (h : o + 1 = Lf) : TR.flt fr ua Lf Lu ff (Behind2 fr ua Lf Lu ff) 5 sz kk sa ka t o r fl g := by
  obtain ⟨as, τ, e, h1, h2⟩ := door5.flt fr ua Lf Lu ff (Behind2 fr ua Lf Lu ff) sz kk sa ka t o r fl g
  exact h2 (load_outLF h1 (by omega) fun σ hσ => ⟨Or.inl (by rw [h]), g, hσ⟩)

theorem out12 (h0 : 0 ≤ t) (ho : 0 ≤ o) (hoL : o < Lf) (h : t = Lu) : TR.flt fr ua Lf Lu ff (Behind2 fr ua Lf Lu ff) 12 sz kk sa ka t o r fl g := by
  obtain ⟨as, τ, e, h1, h2⟩ := door12.flt fr ua Lf Lu ff (Behind2 fr ua Lf Lu ff) sz kk sa ka t o r fl g h0 ho hoL
  exact h2 (load_outRF h1 (by omega) fun σ hσ => ⟨Or.inr (by rw [show t + 1 - 1 = (Lu : Int) by omega]), g, hσ⟩)

theorem out15 (h0 : 0 ≤ t) (h : t = Lu) : TR.flt fr ua Lf Lu ff (Behind2 fr ua Lf Lu ff) 15 sz kk sa ka t o r fl g := by
  obtain ⟨as, τ, e, h1, h2⟩ := door15.flt fr ua Lf Lu ff (Behind2 fr ua Lf Lu ff) sz kk sa ka t o r fl g h0
  exact h2 (load_outRF h1 (by omega) fun σ hσ => ⟨Or.inr (by rw [show t + 1 - 1 = (Lu : Int) by omega]), g, hσ⟩)

end

/-! ## 3. The two inductions -/

/-- **The domain:** the k arguments come to their end and the text fits the buffer; or the room, which is no more than the buffer, is less than the text. -/
def Safe (S : List Nat) (dn : Bool) (D Lu : Nat) : Prop := (dn = true ∧ S.length ≤ Lu) ∨ (D < S.length ∧ D ≤ Lu)

/-- The answer: `user_args` if the arguments came to their end inside of the room, else NULL. -/
def vOut (S : List Nat) (dn : Bool) (D : Nat) : Atom₂ := if dn = true ∧ S.length ≤ D then vT else vF

/-- `user_args` at the end: the text with its last byte made a NUL; or, with NULL, the first D bytes of it. -/
def hOut (ua : Int) (fu : Int → Int) (S : List Nat) (dn : Bool) (D : Nat) : Int → Int :=
  if dn = true ∧ S.length ≤ D then put ua (S.dropLast ++ [0]) fu else put ua (S.take D) fu

theorem safe_fits {S : List Nat} {dn : Bool} {D Lu : Nat} (h : D ≤ Lu) : Safe S dn D Lu ↔ dn = true ∨ D < S.length := by
  unfold Safe
  constructor
  · rintro (⟨h1, -⟩ | ⟨h1, -⟩)
    · exact .inl h1
    · exact .inr h1
  · rintro (h1 | h1)
    · by_cases h2 : S.length ≤ Lu
      · exact .inl ⟨h1, h2⟩
      · exact .inr ⟨by omega, h⟩
    · exact .inr ⟨h1, h⟩

/-- The return of NULL with the room used up: P is the first D bytes of the text, and something is still to be written. -/
theorem full {fr ua : Int} {Lf Lu : Nat} {ff fu : Int → Int} {S P q : List Nat} {dn : Bool} {sz kk sa ka : BitVec 64} {t o r : Int} (hq : 0 < q.length) (hall : P ++ q = S)
    (hP : (P.length : Int) = t) (ht : t = sa.toNat) :
    TR fr ua Lf Lu ff (PostV fr ua Lf Lu ff (vOut S dn sa.toNat) (hOut ua fu S dn sa.toNat)) 18 sz kk sa ka t o r true (put ua P fu) := by
  have hl : P.length + q.length = S.length := by rw [← hall, List.length_append]
  have hlt : ¬ (dn = true ∧ S.length ≤ sa.toNat) := fun h => by have := h.2; omega
  have htk : S.take sa.toNat = P := by rw [← hall, show sa.toNat = P.length by omega, List.take_left]
  simp only [vOut, hOut, if_neg hlt, htk]
  exact d18F _ _ _ _ _ _ _ _

/-- **The runs that return:** P is written, `p2Out` gives R for what is left of `from`, and P ++ R is the whole text S. -/
theorem safe3 {fr ua : Int} {Lf Lu : Nat} {ff fu : Int → Int} {S : List Nat} {dn : Bool} (sz kk sa : BitVec 64) (hs : Safe S dn sa.toNat Lu) :
    ∀ (m : Nat) (t o : Int) (P R : List Nat) (ka : BitVec 64) (n : Nat), m = ((Lf : Int) - o).toNat → 0 ≤ o → o ≤ Lf → (P.length : Int) = t → t ≤ sa.toNat → ka.toNat = n + 1 →
      p2Out (bsR fr ff Lf o) (n + 1) = (R, dn) → P ++ R = S →
      TR fr ua Lf Lu ff (PostV fr ua Lf Lu ff (vOut S dn sa.toNat) (hOut ua fu S dn sa.toNat)) 3 sz kk sa ka t o 0 false (put ua P fu) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro t o P R ka n hm ho hoL' hP htD hka hp hall
    have hlen : P.length + R.length = S.length := by rw [← hall, List.length_append]
    have hcell : t < sa.toNat → 0 < R.length → t < Lu := by
      intro h1 h2
      rcases hs with ⟨-, h⟩ | ⟨-, h⟩ <;> omega
    have stop : R = [] → dn = false → False := by
      intro h1 h2
      rw [h1, List.length_nil] at hlen
      rcases hs with ⟨h, -⟩ | ⟨h, -⟩
      · rw [h2] at h; cases h
      · omega
    have copy : ∀ (o' : Int) (R' : List Nat), o ≤ o' → o' < Lf → p2Out (bsR fr ff Lf (o' + 1)) (n + 1) = (R', dn) → R = byt fr ff o' :: R' →
        TR fr ua Lf Lu ff (PostV fr ua Lf Lu ff (vOut S dn sa.toNat) (hOut ua fu S dn sa.toNat)) 10 sz kk sa ka t o' 0 false (put ua P fu) := by
      intro o' R' h1 h2 h3 h4
      have hR : 0 < R.length := by rw [h4, List.length_cons]; omega
      refine s10 (by omega) htD (fun e => full hR hall hP e) (fun hlt => s12_3 (by omega) (hcell hlt hR) (by omega) h2 hP ?_)
      exact ih _ (by omega) (t + 1) (o' + 1) (P ++ [byt fr ff o']) R' ka n rfl (by omega) (by omega) (by simp; omega) (by omega) hka h3
        (by rw [List.append_assoc, List.singleton_append, ← h4]; exact hall)
    rcases Int.lt_or_eq_of_le hoL' with hoL | hoe
    · have hr := bsR_succ fr ff Lf o hoL
      rw [hr] at hp
      by_cases h0 : byt fr ff o = 0
      · rw [h0, p2Out_nul] at hp
        obtain ⟨R', hs', hR'⟩ := out1_eq hp
        have hR : 0 < R.length := by rw [hR', List.length_cons]; omega
        have hka' : (ka + BitVec.ofNat 64 18446744073709551615).toNat = n := by rw [toNat_dec64 ka (by omega)]; omega
        refine s3_13 ho hoL h0 (s13 (by omega) htD (fun e => full hR hall hP e) (fun hlt => s15_1 (by omega) (hcell hlt hR) ho hoL hP ?_))
        have hc := hcell hlt hR
        cases n with
        | zero =>
          rw [p2Out_zero] at hs'
          have e1 : R' = [] := (congrArg Prod.fst hs').symm
          have e2 : dn = true := (congrArg Prod.snd hs').symm
          have hSe : P ++ [32] = S := by rw [← hall, hR', e1]
          have hv : dn = true ∧ S.length ≤ sa.toNat := ⟨e2, by rw [← hSe, List.length_append, List.length_singleton]; omega⟩
          rw [show vOut S dn sa.toNat = vT from if_pos hv, show hOut ua fu S dn sa.toNat = put ua (S.dropLast ++ [0]) fu from if_pos hv, ← hSe]
          exact s1_17 hka' (s17 (by simp; omega) (by omega) (by omega))
        | succ n =>
          exact s1_3 hka' (ih _ (by omega) (t + 1) (o + 1) (P ++ [32]) R' _ n rfl (by omega) (by omega) (by simp; omega) (by omega) hka' hs'
            (by rw [List.append_assoc, List.singleton_append, ← hR']; exact hall))
      · by_cases h9 : byt fr ff o = 92
        · rcases Int.lt_or_eq_of_le (show o + 1 ≤ (Lf : Int) by omega) with ho1 | ho1
          · have hr1 := bsR_succ fr ff Lf (o + 1) ho1
            rw [h9, hr1] at hp
            by_cases h1 : byt fr ff (o + 1) = 0
            · rw [p2Out_bs_nul h1, ← hr1] at hp
              obtain ⟨R', hs', hR'⟩ := out1_eq hp
              exact s3_4 ho hoL h0 (s4_5 ho hoL h9 (s5_10 ho ho1 h1 (copy o R' (Int.le_refl o) hoL hs' (by rw [h9]; exact hR'))))
            · cases hc : isSp (byt fr ff (o + 1)) with
              | true =>
                rw [p2Out_sp hc, ← hr1] at hp
                obtain ⟨R', hs', hR'⟩ := out1_eq hp
                exact s3_4 ho hoL h0 (s4_5 ho hoL h9 (s5_6 ho ho1 h1 (s6_10 ho ho1 hc (copy o R' (Int.le_refl o) hoL hs' (by rw [h9]; exact hR')))))
              | false =>
                rw [p2Out_esc h1 hc] at hp
                obtain ⟨R', hs', hR'⟩ := out1_eq hp
                exact s3_4 ho hoL h0 (s4_5 ho hoL h9 (s5_6 ho ho1 h1 (s6_9 ho ho1 hc (s9_10 ho hoL (copy (o + 1) R' (by omega) ho1 hs' hR')))))
          · exfalso
            rw [h9, ho1, bsR_end, p2Out_bs_end] at hp
            exact stop (congrArg Prod.fst hp).symm (congrArg Prod.snd hp).symm
        · rw [p2Out_keep h0 h9] at hp
          obtain ⟨R', hs', hR'⟩ := out1_eq hp
          exact s3_4 ho hoL h0 (s4_10 ho hoL h9 (copy o R' (Int.le_refl o) hoL hs' hR'))
    · exfalso
      rw [hoe, bsR_end, p2Out_nil] at hp
      exact stop (congrArg Prod.fst hp).symm (congrArg Prod.snd hp).symm

/-- **The runs that fault:** the same, with P ++ R outside of the domain. The room is never used up on the way. -/
theorem fault3 {fr ua : Int} {Lf Lu : Nat} {ff fu : Int → Int} {dn : Bool} (sz kk sa : BitVec 64) :
    ∀ (m : Nat) (t o : Int) (P R : List Nat) (ka : BitVec 64) (n : Nat), m = ((Lf : Int) - o).toNat → 0 ≤ o → o ≤ Lf → (P.length : Int) = t → t ≤ sa.toNat → t ≤ Lu → ka.toNat = n + 1 →
      p2Out (bsR fr ff Lf o) (n + 1) = (R, dn) → ¬ Safe (P ++ R) dn sa.toNat Lu →
      TR.flt fr ua Lf Lu ff (Behind2 fr ua Lf Lu ff) 3 sz kk sa ka t o 0 false (put ua P fu) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro t o P R ka n hm ho hoL' hP htD htL hka hp hn
    have room : 0 < R.length → t < sa.toNat := by
      intro h
      by_contra hc
      exact hn (.inr ⟨by rw [List.length_append]; omega, by omega⟩)
    have copy : ∀ (o' : Int) (R' : List Nat), o ≤ o' → o' < Lf → p2Out (bsR fr ff Lf (o' + 1)) (n + 1) = (R', dn) → R = byt fr ff o' :: R' →
        TR.flt fr ua Lf Lu ff (Behind2 fr ua Lf Lu ff) 10 sz kk sa ka t o' 0 false (put ua P fu) := by
      intro o' R' h1 h2 h3 h4
      have hlt := room (by rw [h4, List.length_cons]; omega)
      refine s10.flt (by omega) htD (fun e => absurd e (by omega)) (fun _ => ?_)
      rcases Int.lt_or_eq_of_le htL with h | h
      · exact s12_3.flt (by omega) h (by omega) h2 hP (ih _ (by omega) (t + 1) (o' + 1) (P ++ [byt fr ff o']) R' ka n rfl (by omega) (by omega) (by simp; omega) (by omega) (by omega) hka h3
          (by rw [List.append_assoc, List.singleton_append, ← h4]; exact hn))
      · exact out12 (by omega) (by omega) h2 h
    rcases Int.lt_or_eq_of_le hoL' with hoL | hoe
    · have hr := bsR_succ fr ff Lf o hoL
      rw [hr] at hp
      by_cases h0 : byt fr ff o = 0
      · rw [h0, p2Out_nul] at hp
        obtain ⟨R', hs', hR'⟩ := out1_eq hp
        have hlt := room (by rw [hR', List.length_cons]; omega)
        have hka' : (ka + BitVec.ofNat 64 18446744073709551615).toNat = n := by rw [toNat_dec64 ka (by omega)]; omega
        refine s3_13.flt ho hoL h0 (s13.flt (by omega) htD (fun e => absurd e (by omega)) (fun _ => ?_))
        rcases Int.lt_or_eq_of_le htL with h | h
        · refine s15_1.flt (by omega) h ho hoL hP ?_
          cases n with
          | zero =>
            exfalso
            rw [p2Out_zero] at hs'
            have e1 : R' = [] := (congrArg Prod.fst hs').symm
            have e2 : dn = true := (congrArg Prod.snd hs').symm
            exact hn (.inl ⟨e2, by rw [hR', e1, List.length_append, List.length_singleton]; omega⟩)
          | succ n =>
            exact s1_3.flt hka' (ih _ (by omega) (t + 1) (o + 1) (P ++ [32]) R' _ n rfl (by omega) (by omega) (by simp; omega) (by omega) (by omega) hka' hs'
              (by rw [List.append_assoc, List.singleton_append, ← hR']; exact hn))
        · exact out15 (by omega) h
      · by_cases h9 : byt fr ff o = 92
        · rcases Int.lt_or_eq_of_le (show o + 1 ≤ (Lf : Int) by omega) with ho1 | ho1
          · have hr1 := bsR_succ fr ff Lf (o + 1) ho1
            rw [h9, hr1] at hp
            by_cases h1 : byt fr ff (o + 1) = 0
            · rw [p2Out_bs_nul h1, ← hr1] at hp
              obtain ⟨R', hs', hR'⟩ := out1_eq hp
              exact s3_4.flt ho hoL h0 (s4_5.flt ho hoL h9 (s5_10.flt ho ho1 h1 (copy o R' (Int.le_refl o) hoL hs' (by rw [h9]; exact hR'))))
            · cases hc : isSp (byt fr ff (o + 1)) with
              | true =>
                rw [p2Out_sp hc, ← hr1] at hp
                obtain ⟨R', hs', hR'⟩ := out1_eq hp
                exact s3_4.flt ho hoL h0 (s4_5.flt ho hoL h9 (s5_6.flt ho ho1 h1 (s6_10.flt ho ho1 hc (copy o R' (Int.le_refl o) hoL hs' (by rw [h9]; exact hR')))))
              | false =>
                rw [p2Out_esc h1 hc] at hp
                obtain ⟨R', hs', hR'⟩ := out1_eq hp
                exact s3_4.flt ho hoL h0 (s4_5.flt ho hoL h9 (s5_6.flt ho ho1 h1 (s6_9.flt ho ho1 hc (s9_10.flt ho hoL (copy (o + 1) R' (by omega) ho1 hs' hR')))))
          · exact s3_4.flt ho hoL h0 (s4_5.flt ho hoL h9 (out5 ho1))
        · rw [p2Out_keep h0 h9] at hp
          obtain ⟨R', hs', hR'⟩ := out1_eq hp
          exact s3_4.flt ho hoL h0 (s4_10.flt ho hoL h9 (copy o R' (Int.le_refl o) hoL hs' hR'))
    · exact out3 hoe

/-- The call, inside of the domain: the partial claim. -/
theorem p2_claim {ua fr size k : Int} {Lu Lf : Nat} {fu ff : Int → Int} {S : List Nat} {dn : Bool} (hk : (BitVec.ofInt 64 k).toNat ≠ 0)
    (hS : p2Out (bsR fr ff Lf 0) (BitVec.ofInt 64 k).toNat = (S, dn)) (hs : Safe S dn (BitVec.ofInt 64 size).toNat Lu) :
    Triple (RegionAt fr Lf ff ∗ RegionAt ua Lu fu) (eUnescPacked ua size fr k)
      (PostV fr ua Lf Lu ff (vOut S dn (BitVec.ofInt 64 size).toNat) (hOut ua fu S dn (BitVec.ofInt 64 size).toNat)) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hk
  have hn' : (BitVec.ofInt 64 k).toNat = n + 1 := hn
  rw [hn'] at hS
  have H := safe3 (ua := ua) (fu := fu) (BitVec.ofInt 64 size) (BitVec.ofInt 64 k) (BitVec.ofInt 64 size) hs _ 0 0 [] S (BitVec.ofInt 64 k) n rfl (Int.le_refl 0) (by omega) (by simp) (by omega) hn' hS
    (List.nil_append _)
  rw [put_nil] at H
  exact e0 hn' H

totalise p2_claim

/-- The call, outside of it: the run reaches a refused load. -/
theorem p2_fault {ua fr size k : Int} {Lu Lf : Nat} {fu ff : Int → Int} {S : List Nat} {dn : Bool} (hk : (BitVec.ofInt 64 k).toNat ≠ 0)
    (hS : p2Out (bsR fr ff Lf 0) (BitVec.ofInt 64 k).toNat = (S, dn)) (hs : ¬ Safe S dn (BitVec.ofInt 64 size).toNat Lu) :
    TripleF (RegionAt fr Lf ff ∗ RegionAt ua Lu fu) (eUnescPacked ua size fr k) (Behind2 fr ua Lf Lu ff) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hk
  have hn' : (BitVec.ofInt 64 k).toNat = n + 1 := hn
  rw [hn'] at hS
  have H := fault3 (ua := ua) (fu := fu) (BitVec.ofInt 64 size) (BitVec.ofInt 64 k) (BitVec.ofInt 64 size) _ 0 0 [] S (BitVec.ofInt 64 k) n rfl (Int.le_refl 0) (by omega) (by simp) (by omega) (by omega) hn' hS
    (by rw [List.nil_append]; exact hs)
  rw [put_nil] at H
  exact e0.flt hn' H

/-! ## 4. The claims, about runs -/

section
variable (ua fr size k : Int) (Lu Lf : Nat) (fu ff : Int → Int) (hk : (BitVec.ofInt 64 k).toNat ≠ 0)
  (σ : Store) (hσ : (RegionAt fr Lf ff ∗ RegionAt ua Lu fu) σ) (hw : Store.WF σ)
include hk hσ hw

/-- **Inside of the domain:** no state of the run faults, and it returns: `user_args` with the text in it, its last byte made a NUL, where the k arguments come to their end inside of the room; else NULL, with the first `size` bytes of the text in the buffer. `from` is as
it was, and so are the cells behind what is written. -/
theorem p2_runs (S : List Nat) (dn : Bool) (hS : p2Out (bsR fr ff Lf 0) (BitVec.ofInt 64 k).toNat = (S, dn)) (hs : Safe S dn (BitVec.ofInt 64 size).toNat Lu) :
    (∀ c, Steps₂ (eUnescPacked ua size fr k, σ) c → ¬ Faults c) ∧
    ∃ a σ', Steps₂ (eUnescPacked ua size fr k, σ) (.ret a, σ') ∧ Atom.eval a = some (vOut S dn (BitVec.ofInt 64 size).toNat) ∧
      (RegionAt fr Lf ff ∗ RegionAt ua Lu (hOut ua fu S dn (BitVec.ofInt 64 size).toNat)) σ' := by
  have hd : Store.Disj σ Store.empty := disj_symm (disj_empty_left σ)
  have hw' : Store.WF (σ ⊎ Store.empty) := by rwa [store_empty_union_right]
  obtain ⟨h1, h2⟩ := p2_claim.tot (ua := ua) (size := size) (fu := fu) hk hS hs
  obtain ⟨hsafe, hpost⟩ := h1 σ Store.empty hσ hd hw'
  obtain ⟨a, σ', hs⟩ := h2 σ Store.empty hσ hd hw'
  obtain ⟨v, σq, hv, -, he, -, hval, hreg⟩ := hpost a σ' hs
  rw [store_empty_union_right] at hsafe hs he
  subst he
  exact ⟨hsafe, a, _, hs, by rw [hv, hval], hreg⟩

theorem p2_fault_run (h : ¬ Safe (p2Out (bsR fr ff Lf 0) (BitVec.ofInt 64 k).toNat).1 (p2Out (bsR fr ff Lf 0) (BitVec.ofInt 64 k).toNat).2 (BitVec.ofInt 64 size).toNat Lu) :
    ∃ c, Steps₂ (eUnescPacked ua size fr k, σ) c ∧ LoadOut (Behind2 fr ua Lf Lu ff) Store.empty c := by
  have h0 := p2_fault (ua := ua) (size := size) (fu := fu) hk rfl h
  have h1 := h0 σ Store.empty hσ (disj_symm (disj_empty_left σ)) (by rwa [store_empty_union_right])
  rwa [store_empty_union_right] at h1

/-- **THE EXACT DOMAIN OF THE FIXED LOOP, for any `from`, any `user_args` and any `size`.** -/
theorem p2_safe_iff : (∀ c, Steps₂ (eUnescPacked ua size fr k, σ) c → ¬ Faults c) ↔
    Safe (p2Out (bsR fr ff Lf 0) (BitVec.ofInt 64 k).toNat).1 (p2Out (bsR fr ff Lf 0) (BitVec.ofInt 64 k).toNat).2 (BitVec.ofInt 64 size).toNat Lu := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨c, h1, h2⟩ := p2_fault_run ua fr size k Lu Lf fu ff hk σ hσ hw hn
    exact h c h1 (loadOut_faults h2)
  · intro hs
    exact (p2_runs ua fr size k Lu Lf fu ff hk σ hσ hw _ _ rfl hs).1

/-- **With a `size` that is at most the buffer:** the loop is safe if and only if `from` holds at least k NULs, or the room runs out before `from` does. -/
theorem p2_safe_iff_fits (hsz : (BitVec.ofInt 64 size).toNat ≤ Lu) : (∀ c, Steps₂ (eUnescPacked ua size fr k, σ) c → ¬ Faults c) ↔
    (BitVec.ofInt 64 k).toNat ≤ (bsR fr ff Lf 0).count 0 ∨ (BitVec.ofInt 64 size).toNat < (p2Out (bsR fr ff Lf 0) (BitVec.ofInt 64 k).toNat).1.length :=
  (p2_safe_iff ua fr size k Lu Lf fu ff hk σ hσ hw).trans ((safe_fits hsz).trans (or_congr (p2Out_done _ _) Iff.rfl))

/-- **There is one kind of fault:** every state of the run that faults is a refused load of the FIRST cell behind `from` or behind `user_args`. (Behind `user_args` that load is T's probe for `to++`; the C writes there.) -/
theorem p2_fault_is_behind (c : Config) (hs : Steps₂ (eUnescPacked ua size fr k, σ) c) (hc : Faults c) :
    ∃ as τ e q j σ' g, c = (.letOp .load as τ e, σ') ∧ Atom.evalL as = some [.const (.cap q), .const (.int j)] ∧
      (q = fr ∧ j = (Lf : Int) ∨ q = ua ∧ j = (Lu : Int)) ∧ (RegionAt fr Lf ff ∗ RegionAt ua Lu g) σ' := by
  have hn := fun h => (p2_safe_iff ua fr size k Lu Lf fu ff hk σ hσ hw).2 h c hs hc
  obtain ⟨c', hs', hc'⟩ := p2_fault_run ua fr size k Lu Lf fu ff hk σ hσ hw hn
  obtain rfl := stuck_unique hs hs' hc.2 (loadOut_faults hc').2
  obtain ⟨as, τ, e, q, j, σ', he, -, hvs, -, hb, g, hg⟩ := hc'
  refine ⟨as, τ, e, q, j, σ', g, by rw [he, store_empty_union_right], hvs, ?_, hg⟩
  rcases hb with hb | hb
  · injection hb with h1 h2
    injection h1 with h1; injection h1 with h1
    injection h2 with h2; injection h2 with h2
    exact Or.inl ⟨h1, h2⟩
  · injection hb with h1 h2
    injection h1 with h1; injection h1 with h1
    injection h2 with h2; injection h2 with h2
    exact Or.inr ⟨h1, h2⟩

end

theorem vOut_true (S : List Nat) (D : Nat) : vOut S true D = vOfP S D := by simp [vOut, vOfP]
theorem hOut_true (ua : Int) (fu : Int → Int) (S : List Nat) (D : Nat) : hOut ua fu S true D = hOfP ua fu S D := by simp [hOut, hOfP]

/-- Row 552's theorem, `unesc_packed_value`, word for word: an instance. -/
theorem p2_value (ua fr size k : Int) (Lu Lf : Nat) (fu ff : Int → Int) (zs : List Int)
    (hsz : (BitVec.ofInt 64 size).toNat ≤ Lu) (hk : (BitVec.ofInt 64 k).toNat = zs.length) (hne : zs ≠ [])
    (hseg : Seg fr Lf ff 0 zs) :
    Triple (RegionAt fr Lf ff ∗ RegionAt ua Lu fu) (eUnescPacked ua size fr k)
      (PostV fr ua Lf Lu ff (vOfP (joinS fr ff 0 zs) (BitVec.ofInt 64 size).toNat)
        (hOfP ua fu (joinS fr ff 0 zs) (BitVec.ofInt 64 size).toNat)) := by
  have h := p2_claim (ua := ua) (size := size) (fu := fu) (k_ne k zs hk hne) (by rw [hk]; exact join_text fr Lf ff zs 0 hseg) ((safe_fits hsz).2 (.inl rfl))
  rwa [vOut_true, hOut_true] at h

/-- **With the size that sudo's caller computes,** each argument's length and one more, or a larger one, and a buffer that has it: the right text, and never NULL. -/
theorem p2_callers_size (ua fr size k : Int) (Lu Lf : Nat) (fu ff : Int → Int) (zs : List Int)
    (hsz : (BitVec.ofInt 64 size).toNat ≤ Lu) (hcall : endOf 0 zs ≤ ((BitVec.ofInt 64 size).toNat : Int)) (hk : (BitVec.ofInt 64 k).toNat = zs.length) (hne : zs ≠ [])
    (hseg : Seg fr Lf ff 0 zs) :
    Triple (RegionAt fr Lf ff ∗ RegionAt ua Lu fu) (eUnescPacked ua size fr k) (PostV fr ua Lf Lu ff vT (put ua ((joinS fr ff 0 zs).dropLast ++ [0]) fu)) := by
  have h := p2_value ua fr size k Lu Lf fu ff zs hsz hk hne hseg
  have hl : (joinS fr ff 0 zs).length ≤ (BitVec.ofInt 64 size).toNat := by
    have i := joinS_length fr Lf ff zs 0 hseg
    omega
  rwa [show vOfP (joinS fr ff 0 zs) (BitVec.ofInt 64 size).toNat = vT from if_pos hl,
    show hOfP ua fu (joinS fr ff 0 zs) (BitVec.ofInt 64 size).toNat = put ua ((joinS fr ff 0 zs).dropLast ++ [0]) fu from if_pos hl] at h

/-! ## 5. The old loop and the fixed one -/

/-- The cell of the right region. -/
theorem right_lookup {A : Assn} {p : Int} {n : Nat} {f : Int → Int} {σ : Store} (h : (A ∗ RegionAt p n f) σ) {a : Int} (ha : Store.InRegion a p n) : σ.H.lookup a = some (f a) := by
  obtain ⟨σ1, σ2, hd, he, -, h2⟩ := h
  have hl : σ2.H.lookup a = some (f a) := by rw [h2.2 a, if_pos ha]
  have hm : a ∈ σ2.H := Finmap.mem_iff.2 ⟨_, hl⟩
  have hn : a ∉ σ1.H := fun h => hd.1 a h hm
  rw [he]
  show (σ1.H ∪ σ2.H).lookup a = _
  rw [Finmap.lookup_union_right hn, hl]

section
variable (ua fr size k : Int) (Lu Lf : Nat) (fu ff : Int → Int)
  (σ : Store) (hσ : (RegionAt fr Lf ff ∗ RegionAt ua Lu fu) σ) (hw : Store.WF σ)
include hσ hw

/-- **The fix takes no input away:** with a `size` that is at most the buffer, on every store on which the old loop is safe the fixed one is. -/
theorem p1_safe_p2_safe (hk : (BitVec.ofInt 64 k).toNat ≠ 0) (hsz : (BitVec.ofInt 64 size).toNat ≤ Lu)
    (h : ∀ c, Steps₂ (eUnescPackedP1 ua size fr k, σ) c → ¬ Faults c) : ∀ c, Steps₂ (eUnescPacked ua size fr k, σ) c → ¬ Faults c := by
  obtain ⟨S, hS, -⟩ := (p1_safe_iff ua fr size k Lu Lf fu ff hk σ hσ hw).1 h
  exact (p2_safe_iff_fits ua fr size k Lu Lf fu ff hk σ hσ hw hsz).2 (.inl (p1Out_count _ _ _ hS).1)

/-- **And where the old loop is safe, the two do the same if and only if no argument ends in an unescaped backslash.** `size` is the buffer's. -/
theorem p1_p2_same_iff (zs : List Int) (hsz : (BitVec.ofInt 64 size).toNat = Lu) (hz : (BitVec.ofInt 64 k).toNat = zs.length) (hne : zs ≠ []) (hseg : Seg fr Lf ff 0 zs)
    (h : ∀ c, Steps₂ (eUnescPackedP1 ua size fr k, σ) c → ¬ Faults c) :
    ∃ a₁ σ₁ a₂ σ₂, Steps₂ (eUnescPackedP1 ua size fr k, σ) (.ret a₁, σ₁) ∧ Steps₂ (eUnescPacked ua size fr k, σ) (.ret a₂, σ₂) ∧
      ((Atom.eval a₁ = Atom.eval a₂ ∧ ∀ i : Nat, i < Lu → σ₁.H.lookup (ua + (i : Int)) = σ₂.H.lookup (ua + (i : Int))) ↔ NoBug fr ff 0 zs) := by
  have hk := k_ne k zs hz hne
  obtain ⟨S, hS, hL⟩ := (p1_safe_iff ua fr size k Lu Lf fu ff hk σ hσ hw).1 h
  obtain ⟨-, a₁, σ₁, hs1, hv1, hr1⟩ := p1_runs ua fr size k Lu Lf fu ff hk σ hσ hw S hS hL
  obtain ⟨-, a₂, σ₂, hs2, hv2, hr2⟩ := p2_runs ua fr size k Lu Lf fu ff hk σ hσ hw _ _ (by rw [hz]; exact join_text fr Lf ff zs 0 hseg) ((safe_fits (by omega)).2 (.inl rfl))
  refine ⟨a₁, σ₁, a₂, σ₂, hs1, hs2, ?_⟩
  rw [hz] at hS
  have hin : ∀ {i : Nat}, i < Lu → Store.InRegion (ua + (i : Int)) ua Lu := fun hi => by unfold Store.InRegion; constructor <;> omega
  constructor
  · rintro ⟨he, hc⟩
    by_contra hb
    obtain ⟨u, x, y, rfl, hj, hx, hy⟩ := wrong_text fr Lf ff zs 0 S hseg hb hS
    have hfit : (joinS fr ff 0 zs).length ≤ (BitVec.ofInt 64 size).toNat := by
      by_contra hn
      rw [hv1, hv2, show vOut (joinS fr ff 0 zs) true (BitVec.ofInt 64 size).toNat = vF from if_neg fun h => hn h.2] at he
      simp [vT, vF] at he
    rw [show hOut ua fu (joinS fr ff 0 zs) true (BitVec.ofInt 64 size).toNat = put ua ((joinS fr ff 0 zs).dropLast ++ [0]) fu from if_pos ⟨rfl, hfit⟩] at hr2
    rw [List.length_append, List.length_cons] at hL
    have hu : u.length < Lu := by omega
    have i := hc u.length hu
    rw [right_lookup hr1 (hin hu), right_lookup hr2 (hin hu), hj, dropLast_mid u 92 hy, dropLast_mid u 0 hx, put_at, put_at] at i
    exact absurd (Option.some.inj i) (by decide)
  · intro hb
    rw [join_clean fr Lf ff zs 0 hseg hb] at hS
    obtain rfl := Option.some.inj hS
    have hfit : true = true ∧ (joinS fr ff 0 zs).length ≤ (BitVec.ofInt 64 size).toNat := ⟨rfl, by omega⟩
    rw [show vOut (joinS fr ff 0 zs) true (BitVec.ofInt 64 size).toNat = vT from if_pos hfit] at hv2
    rw [show hOut ua fu (joinS fr ff 0 zs) true (BitVec.ofInt 64 size).toNat = put ua ((joinS fr ff 0 zs).dropLast ++ [0]) fu from if_pos hfit] at hr2
    exact ⟨hv1.trans hv2.symm, fun i hi => (right_lookup hr1 (hin hi)).trans (right_lookup hr2 (hin hi)).symm⟩

end

/-! ## 6. Closed instances, on RefuteUnescD6's stores: `from` is `\` NUL `x` NUL -/

section
open Brownfield.SR (pre_of wst byteF)
open Brownfield.SRD (bV1 kV1 LuV1 preV1)

/-- k = 2, four cells, `size` 4: the right text, `\` space `x` NUL. (The old loop reads behind `from` there: `p1_V1`.) -/
theorem p2_V1 : ∃ a σ', Steps₂ (eUnescPacked bV1.length LuV1 0 kV1, wst bV1 LuV1) (.ret a, σ') ∧ Atom.eval a = some vT ∧
    (RegionAt 0 bV1.length (byteF bV1) ∗ RegionAt bV1.length LuV1 (put bV1.length [92, 32, 120, 0] (fun _ => 0))) σ' :=
  (p2_runs bV1.length 0 LuV1 kV1 LuV1 bV1.length (fun _ => 0) (byteF bV1) (by decide) _ preV1.1 preV1.2 [92, 32, 120, 32] true (by decide +kernel) (.inl ⟨rfl, by decide⟩)).2

theorem preV1w : (RegionAt 0 bV1.length (byteF bV1) ∗ RegionAt bV1.length 3 (fun _ => 0)) (wst bV1 3) ∧ Store.WF (wst bV1 3) :=
  pre_of bV1 3 (by decide) (by decide) rfl rfl (by decide) (by decide)

/-- **k = 3, one argument more than there is, and three cells:** the room runs out first, and it returns NULL. -/
theorem p2_short_null : ∃ a σ', Steps₂ (eUnescPacked bV1.length 3 0 3, wst bV1 3) (.ret a, σ') ∧ Atom.eval a = some vF ∧
    (RegionAt 0 bV1.length (byteF bV1) ∗ RegionAt bV1.length 3 (put bV1.length [92, 32, 120] (fun _ => 0))) σ' :=
  (p2_runs bV1.length 0 3 3 3 bV1.length (fun _ => 0) (byteF bV1) (by decide) _ preV1w.1 preV1w.2 [92, 32, 120, 32] false (by decide +kernel) (.inr ⟨by decide, by decide⟩)).2

/-- **The same with four cells:** now `from` runs out first, and the loop reads behind it. -/
theorem p2_short_fault : ¬ ∀ c, Steps₂ (eUnescPacked bV1.length 4 0 3, wst bV1 LuV1) c → ¬ Faults c := by
  intro h
  have i := (p2_safe_iff_fits bV1.length 0 4 3 LuV1 bV1.length (fun _ => 0) (byteF bV1) (by decide) _ preV1.1 preV1.2 (by decide)).1 h
  revert i
  decide +kernel

/-- **k = 2, a `size` of 4 and three cells:** the arguments are there, and it writes behind `user_args`. -/
theorem p2_lie_fault : ¬ ∀ c, Steps₂ (eUnescPacked bV1.length 4 0 2, wst bV1 3) c → ¬ Faults c := by
  intro h
  have i := (p2_safe_iff bV1.length 0 4 2 3 bV1.length (fun _ => 0) (byteF bV1) (by decide) _ preV1w.1 preV1w.2).1 h
  revert i
  unfold Safe
  decide +kernel

end

end Brownfield.SP2

#print axioms Brownfield.SP2.p2_runs
#print axioms Brownfield.SP2.p2_safe_iff
#print axioms Brownfield.SP2.p2_safe_iff_fits
#print axioms Brownfield.SP2.p2_fault_is_behind
#print axioms Brownfield.SP2.p2_value
#print axioms Brownfield.SP2.p2_callers_size
#print axioms Brownfield.SP2.p1_safe_p2_safe
#print axioms Brownfield.SP2.p1_p2_same_iff
#print axioms Brownfield.SP2.p2_V1
#print axioms Brownfield.SP2.p2_short_null
#print axioms Brownfield.SP2.p2_short_fault
#print axioms Brownfield.SP2.p2_lie_fault
