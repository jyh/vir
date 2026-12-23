/-
  STATUS-vir row 823 S3b-2 (PREDICTIONS-UNESC-W-S3B2; written BY HAND): the ENTRY of sudo 1.9.5p2's set_cmnd W twin, its 11
  blocks with no D6 counterpart (PRICE-UNESC-W-0B §1): the sizing walk and the set-up, ending in S3b-1's outer loop.
  - `w3V1`/`w3V2`: the inner strlen loop (blocks 3–4, D7's `while ((*av)[d7]) d7++`) on s1 or s2 THROUGH THE TAG DISPATCH at
    offset `toIntS d7` (d7 = ofInt 64 c, c < 2^63), by strong induction on z − c (GreenCaresSizeCvV's z1 form), to block 5 at z;
  - `w1V`: the outer sizing walk at block 1 by induction on the tags NewArgv holds from av (S3b-1's `TagsAt`): blocks 2, 3–4,
    5 (`size += d7 + 1`) and 6 (`av++`, av's probe), to block 7 with size = ofInt 64 (acc + sizeW …);
  - `w7V`: blocks 7 (`size == 0`, refuted by the size facts), 8 (heapcap's `ite false`: the allocator's contract) and 10
    (`to := user_args`, `av := NewArgv + 1`, av's probe), to block 11;
  - `w0V`: block 0 (every scalar slot set, NewArgv's probe at 0), then the sizing walk from av = 1, then S3b-1's `w11V`: the
    value post `vOfP S D` / `hOfP call fu S D` with S = joinW … ts and D = (ofInt 64 (sizeW … ts)).toNat.
  DECLARED: under --in-tag the caller's pointer array holds TAGS (0 NULL, j the caller's string s_j), not addresses, so
  the program is not byte-for-byte sudo's caller.
-/
import Brownfield.GreenUnescWJV2b

namespace Brownfield.WV
open VIRC VIRL1 VIRL2
open Brownfield.SL (not_dec_true)
open Brownfield.SU (unesc bsR put put_nil vT vF dec_false)
open Brownfield.SD (hOfP vOfP NoZr)

/-- A positive size under 2^64 is not the zero word. -/
theorem ofInt64_ne0 {N : Int} (h1 : 1 ≤ N) (h2 : N < 18446744073709551616) : BitVec.ofInt 64 N ≠ 0#64 := by
  intro h
  have h' := congrArg BitVec.toNat h
  simp at h' <;> omega

theorem sizeW_nonneg (z1 z2 : Int) (h1 : 0 ≤ z1) (h2 : 0 ≤ z2) : ∀ ts : List Int, 0 ≤ sizeW z1 z2 ts := by
  intro ts
  induction ts with
  | nil => simp [sizeW]
  | cons t ts ih => simp only [sizeW]; split <;> omega

theorem sizeW_pos (z1 z2 : Int) (h1 : 0 ≤ z1) (h2 : 0 ≤ z2) (ts : List Int) (hne : ts ≠ []) : 1 ≤ sizeW z1 z2 ts := by
  cases ts with
  | nil => exact absurd rfl hne
  | cons t ts => have := sizeW_nonneg z1 z2 h1 h2 ts; simp only [sizeW]; split <;> omega

/-- The zero word as T writes it (`ofNat`) is `ofInt 64 0`; stated at `BitVec 64` and passed by `exact`, because a `decide` at
  the stepped width `Width.w64.n` finds no `Decidable` instance (bf-898, ADDENDUM 1). -/
theorem ofNat0_ofInt0 : BitVec.ofNat 64 0 = BitVec.ofInt 64 0 := by decide

section
variable {NewArgv call s1 s2 : Int} {La Lc L1 L2 : Nat} {fa f1 f2 fu : Int → Int}

/-- Blocks 3–4 with the tag 1 at av: the strlen loop on s1 through the dispatch, by strong induction on z1 − c, d7 = ofInt 64 c;
  at s1's zero (z1) it leaves for block 5 with d7 = ofInt 64 z1 (H5). -/
theorem w3V1 (v0 : Atom₂) (hC : Int → Int) (sz : BitVec 64) (av t o r : Int) (fl : Bool) (tg : Int) (g : Int → Int)
    (hfa : fa (NewArgv + av) = 1) (ha0 : 0 ≤ av) (haL : av < (La : Int))
    (hbyte1 : ∀ j, 0 ≤ j → j < (L1 : Int) → 0 ≤ f1 (s1 + j) ∧ f1 (s1 + j) ≤ 255)
    (z1 : Int) (hz1L : z1 < (L1 : Int)) (hz63 : z1 < 9223372036854775808)
    (hzz1 : BitVec.ofInt 8 (f1 (s1 + z1)) = 0) (hnz1 : NoZr s1 f1 0 z1)
    (H5 : TWv NewArgv call s1 s2 La Lc L1 L2 fa f1 f2 v0 hC 5 sz (BitVec.ofInt 64 z1) av t o r fl tg g) :
    ∀ (k : Nat) (n : BitVec 64) (c : Int), k = (z1 - c).toNat → 0 ≤ c → c ≤ z1 → n = BitVec.ofInt 64 c →
      TWv NewArgv call s1 s2 La Lc L1 L2 fa f1 f2 v0 hC 3 sz n av t o r fl tg g := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro n c hk hc0 hcz hn
    subst hn
    have hcL : c < (L1 : Int) := by omega
    have hbo : 0 ≤ f1 (s1 + c) ∧ f1 (s1 + c) ≤ 255 := hbyte1 c hc0 hcL
    have hbo0 : 0 ≤ f1 (s1 + (0 + c)) ∧ f1 (s1 + (0 + c)) ≤ 255 := by simpa only [Int.zero_add] using hbo
    unfold TWv; refine goWv 3 rfl rfl rfl ?_; (try vnorm FatWv_subst)
    vstepVW4; (try vnorm FatWv_subst)
    vstepVW4; (try vnorm FatWv_subst)
    -- `toIntS d7`: c is in the i64 range (z1 < 2^63)
    refine mopR (vs := [.const (.bits .w64 (BitVec.ofInt 64 c))]) (c := .int c) rfl
      (by rw [constsOf_one, Option.bind_some]; exact toIntS64 (by omega) (by omega)) ?_
    vrunVW4 FatWv_subst
    refine ite_cases rfl rfl (fun hc => ?_) (fun hc => ?_)
    · -- s1[c] ≠ 0: c < z1; block 4 (d7++), then block 3 at c + 1
      have hb : BitVec.ofInt Width.w8.n (f1 (s1 + c)) ≠ 0#Width.w8.n := by
        have h := not_dec_true hc
        simpa only [Int.zero_add] using h
      have hcz' : c < z1 := by
        rcases Int.lt_or_eq_of_le hcz with h | h
        · exact h
        · exfalso; rw [h] at hb; exact hb hzz1
      refine goWv 4 rfl rfl rfl ?_; vrunVW4 FatWv_subst
      exact jWv (ih _ (by omega) _ (c + 1) rfl (by omega) (by omega) (by rw [BitVec.ofInt_add]; rfl)) rfl rfl
    · -- s1[c] = 0: c = z1 by NoZr; block 5
      have hz : BitVec.ofInt Width.w8.n (f1 (s1 + c)) = 0#Width.w8.n := by
        have h := dec_false hc
        simpa only [Int.zero_add] using h
      have hce : c = z1 := by
        rcases Int.lt_or_eq_of_le hcz with h | h
        · exact absurd hz (hnz1 c hc0 h)
        · exact h
      subst hce
      exact jWv H5 rfl rfl

/-- Blocks 3–4 with the tag 2 at av: the strlen loop on s2 (region 4), as w3V1. -/
theorem w3V2 (v0 : Atom₂) (hC : Int → Int) (sz : BitVec 64) (av t o r : Int) (fl : Bool) (tg : Int) (g : Int → Int)
    (hfa : fa (NewArgv + av) = 2) (ha0 : 0 ≤ av) (haL : av < (La : Int))
    (hbyte2 : ∀ j, 0 ≤ j → j < (L2 : Int) → 0 ≤ f2 (s2 + j) ∧ f2 (s2 + j) ≤ 255)
    (z2 : Int) (hz2L : z2 < (L2 : Int)) (hz63 : z2 < 9223372036854775808)
    (hzz2 : BitVec.ofInt 8 (f2 (s2 + z2)) = 0) (hnz2 : NoZr s2 f2 0 z2)
    (H5 : TWv NewArgv call s1 s2 La Lc L1 L2 fa f1 f2 v0 hC 5 sz (BitVec.ofInt 64 z2) av t o r fl tg g) :
    ∀ (k : Nat) (n : BitVec 64) (c : Int), k = (z2 - c).toNat → 0 ≤ c → c ≤ z2 → n = BitVec.ofInt 64 c →
      TWv NewArgv call s1 s2 La Lc L1 L2 fa f1 f2 v0 hC 3 sz n av t o r fl tg g := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro n c hk hc0 hcz hn
    subst hn
    have hcL : c < (L2 : Int) := by omega
    have hbo : 0 ≤ f2 (s2 + c) ∧ f2 (s2 + c) ≤ 255 := hbyte2 c hc0 hcL
    have hbo0 : 0 ≤ f2 (s2 + (0 + c)) ∧ f2 (s2 + (0 + c)) ≤ 255 := by simpa only [Int.zero_add] using hbo
    unfold TWv; refine goWv 3 rfl rfl rfl ?_; (try vnorm FatWv_subst)
    vstepVW4; (try vnorm FatWv_subst)
    vstepVW4; (try vnorm FatWv_subst)
    -- `toIntS d7`: c is in the i64 range (z2 < 2^63)
    refine mopR (vs := [.const (.bits .w64 (BitVec.ofInt 64 c))]) (c := .int c) rfl
      (by rw [constsOf_one, Option.bind_some]; exact toIntS64 (by omega) (by omega)) ?_
    vrunVW4 FatWv_subst
    refine ite_cases rfl rfl (fun hc => ?_) (fun hc => ?_)
    · -- s2[c] ≠ 0: c < z2; block 4 (d7++), then block 3 at c + 1
      have hb : BitVec.ofInt Width.w8.n (f2 (s2 + c)) ≠ 0#Width.w8.n := by
        have h := not_dec_true hc
        simpa only [Int.zero_add] using h
      have hcz' : c < z2 := by
        rcases Int.lt_or_eq_of_le hcz with h | h
        · exact h
        · exfalso; rw [h] at hb; exact hb hzz2
      refine goWv 4 rfl rfl rfl ?_; vrunVW4 FatWv_subst
      exact jWv (ih _ (by omega) _ (c + 1) rfl (by omega) (by omega) (by rw [BitVec.ofInt_add]; rfl)) rfl rfl
    · -- s2[c] = 0: c = z2 by NoZr; block 5
      have hz : BitVec.ofInt Width.w8.n (f2 (s2 + c)) = 0#Width.w8.n := by
        have h := dec_false hc
        simpa only [Int.zero_add] using h
      have hce : c = z2 := by
        rcases Int.lt_or_eq_of_le hcz with h | h
        · exact absurd hz (hnz2 c hc0 h)
        · exact h
      subst hce
      exact jWv H5 rfl rfl

/-- The outer sizing walk at block 1, by induction on the tags ts NewArgv holds from av, size = ofInt 64 acc: each tag's
  strlen loop (w3V1/w3V2), block 5 (`size += d7 + 1`), block 6 (`av++`); the zero after the last tag leaves for block 7 with
  size = ofInt 64 (acc + sizeW … ts) (H7, at any d7 and av). -/
theorem w1V (v0 : Atom₂) (hC : Int → Int) (t o r : Int) (fl : Bool) (tg : Int) (g : Int → Int)
    (hbyte1 : ∀ j, 0 ≤ j → j < (L1 : Int) → 0 ≤ f1 (s1 + j) ∧ f1 (s1 + j) ≤ 255)
    (hbyte2 : ∀ j, 0 ≤ j → j < (L2 : Int) → 0 ≤ f2 (s2 + j) ∧ f2 (s2 + j) ≤ 255)
    (z1 z2 : Int) (hz1 : 0 ≤ z1) (hz1L : z1 < (L1 : Int)) (hz1_63 : z1 < 9223372036854775808)
    (hzz1 : BitVec.ofInt 8 (f1 (s1 + z1)) = 0) (hnz1 : NoZr s1 f1 0 z1)
    (hz2 : 0 ≤ z2) (hz2L : z2 < (L2 : Int)) (hz2_63 : z2 < 9223372036854775808)
    (hzz2 : BitVec.ofInt 8 (f2 (s2 + z2)) = 0) (hnz2 : NoZr s2 f2 0 z2) :
    ∀ (ts : List Int) (acc : Int) (sz d7 : BitVec 64) (av : Int), TagsAt NewArgv fa av ts → 0 ≤ av →
      av + ts.length < (La : Int) → sz = BitVec.ofInt 64 acc →
      (∀ (d7' : BitVec 64) (av' : Int), TWv NewArgv call s1 s2 La Lc L1 L2 fa f1 f2 v0 hC 7
        (BitVec.ofInt 64 (acc + sizeW z1 z2 ts)) d7' av' t o r fl tg g) →
      TWv NewArgv call s1 s2 La Lc L1 L2 fa f1 f2 v0 hC 1 sz d7 av t o r fl tg g := by
  intro ts
  induction ts with
  | nil =>
    intro acc sz d7 av hT ha0 haL hsz H7
    subst hsz
    have hfa : fa (NewArgv + av) = 0 := hT
    simp only [sizeW, Int.add_zero] at H7
    unfold TWv; refine goWv 1 rfl rfl rfl ?_; vrunVW4 FatWv_subst
    exact jWv (H7 _ _) rfl rfl
  | cons tg0 ts' ih =>
    intro acc sz d7 av hT ha0 haL hsz H7
    subst hsz
    obtain ⟨hfa, htg, hT'⟩ := hT
    simp only [List.length_cons] at haL
    rcases htg with rfl | rfl
    · -- tag 1: strlen on s1
      have hs : acc + sizeW z1 z2 (1 :: ts') = acc + (z1 + 1) + sizeW z1 z2 ts' := by simp [sizeW] <;> omega
      rw [hs] at H7
      have H5 : TWv NewArgv call s1 s2 La Lc L1 L2 fa f1 f2 v0 hC 5 (BitVec.ofInt 64 acc) (BitVec.ofInt 64 z1) av t o r fl
          tg g := by
        unfold TWv; refine goWv 5 rfl rfl rfl ?_; vrunVW4 FatWv_subst
        refine goWv 6 rfl rfl rfl ?_; vrunVW4 FatWv_subst
        exact jWv (ih (acc + (z1 + 1)) _ _ (av + 1) hT' (by omega) (by omega)
          (by rw [BitVec.ofInt_add, BitVec.ofInt_add]; rfl) H7) rfl rfl
      unfold TWv; refine goWv 1 rfl rfl rfl ?_; vrunVW4 FatWv_subst
      refine goWv 2 rfl rfl rfl ?_; vrunVW4 FatWv_subst
      exact jWv (w3V1 v0 hC _ av t o r fl tg g hfa ha0 (by omega) hbyte1 z1 hz1L hz1_63 hzz1 hnz1 H5 _ _ 0 rfl
        (Int.le_refl 0) hz1 ofNat0_ofInt0) rfl rfl
    · -- tag 2: strlen on s2
      have hs : acc + sizeW z1 z2 (2 :: ts') = acc + (z2 + 1) + sizeW z1 z2 ts' := by simp [sizeW] <;> omega
      rw [hs] at H7
      have H5 : TWv NewArgv call s1 s2 La Lc L1 L2 fa f1 f2 v0 hC 5 (BitVec.ofInt 64 acc) (BitVec.ofInt 64 z2) av t o r fl
          tg g := by
        unfold TWv; refine goWv 5 rfl rfl rfl ?_; vrunVW4 FatWv_subst
        refine goWv 6 rfl rfl rfl ?_; vrunVW4 FatWv_subst
        exact jWv (ih (acc + (z2 + 1)) _ _ (av + 1) hT' (by omega) (by omega)
          (by rw [BitVec.ofInt_add, BitVec.ofInt_add]; rfl) H7) rfl rfl
      unfold TWv; refine goWv 1 rfl rfl rfl ?_; vrunVW4 FatWv_subst
      refine goWv 2 rfl rfl rfl ?_; vrunVW4 FatWv_subst
      exact jWv (w3V2 v0 hC _ av t o r fl tg g hfa ha0 (by omega) hbyte2 z2 hz2L hz2_63 hzz2 hnz2 H5 _ _ 0 rfl
        (Int.le_refl 0) hz2 ofNat0_ofInt0) rfl rfl

/-- Blocks 7, 8, 10: the size test (size = ofInt 64 N ≠ 0), heapcap's `ite false` (the allocator's contract: call is the
  region), and the copy loop's set-up (to := 0, av := 1, av's probe at 0), to block 11 (H11). Whether the stepper decides the
  size test from hN0 or leaves it as a value branch, both arms are closed. -/
theorem w7V (v0 : Atom₂) (hC : Int → Int) (N : Int) (hN0 : BitVec.ofInt 64 N ≠ 0#64) (hLa : 0 < (La : Int))
    (d7 : BitVec 64) (av t o r : Int) (fl : Bool) (tg : Int) (g : Int → Int)
    (H11 : TWv NewArgv call s1 s2 La Lc L1 L2 fa f1 f2 v0 hC 11 (BitVec.ofInt 64 N) d7 1 0 o r fl tg g) :
    TWv NewArgv call s1 s2 La Lc L1 L2 fa f1 f2 v0 hC 7 (BitVec.ofInt 64 N) d7 av t o r fl tg g := by
  have H8 : TWv NewArgv call s1 s2 La Lc L1 L2 fa f1 f2 v0 hC 8 (BitVec.ofInt 64 N) d7 av t o r fl tg g := by
    unfold TWv; refine goWv 8 rfl rfl rfl ?_; vrunVW4 FatWv_subst
    refine goWv 10 rfl rfl rfl ?_; vrunVW4 FatWv_subst
    exact jWv H11 rfl rfl
  unfold TWv at H8 ⊢; refine goWv 7 rfl rfl rfl ?_; vrunVW4 FatWv_subst
  first
  | exact jWv H8 rfl rfl
  | exact ite_cases rfl rfl (fun hc => absurd (of_decide_eq_true hc) hN0) (fun _ => jWv H8 rfl rfl)

/-- Block 0, then the whole entry: every scalar slot set (size 0, d7 0, av 1, to, from, retval 0, the flag clear, from's tag 0),
  NewArgv's probe at 0, the sizing walk from av = 1 over the tags ts (TagsAt at 1), blocks 7–10, and S3b-1's outer loop from
  block 11 at (t = 0, P = []). The value post is D6's with S = joinW … ts and D the size word's reading. -/
theorem w0V (ts : List Int) (hT : TagsAt NewArgv fa 1 ts) (hLa : (ts.length : Int) + 2 ≤ La) (hne : ts ≠ [])
    (hbyte1 : ∀ j, 0 ≤ j → j < (L1 : Int) → 0 ≤ f1 (s1 + j) ∧ f1 (s1 + j) ≤ 255)
    (hbyte2 : ∀ j, 0 ≤ j → j < (L2 : Int) → 0 ≤ f2 (s2 + j) ∧ f2 (s2 + j) ≤ 255)
    (z1 z2 : Int) (hz1 : 0 ≤ z1) (hz1L : z1 < (L1 : Int)) (hz1_63 : z1 < 9223372036854775808)
    (hzz1 : BitVec.ofInt 8 (f1 (s1 + z1)) = 0) (hnz1 : NoZr s1 f1 0 z1)
    (hz2 : 0 ≤ z2) (hz2L : z2 < (L2 : Int)) (hz2_63 : z2 < 9223372036854775808)
    (hzz2 : BitVec.ofInt 8 (f2 (s2 + z2)) = 0) (hnz2 : NoZr s2 f2 0 z2)
    (hNlt : sizeW z1 z2 ts < 18446744073709551616) (hsz : (BitVec.ofInt 64 (sizeW z1 z2 ts)).toNat ≤ Lc)
    (sz d7 : BitVec 64) (av t o r : Int) (fl : Bool) (tg : Int) :
    TWv NewArgv call s1 s2 La Lc L1 L2 fa f1 f2
      (vOfP (joinW s1 s2 f1 f2 z1 z2 ts) (BitVec.ofInt 64 (sizeW z1 z2 ts)).toNat)
      (hOfP call fu (joinW s1 s2 f1 f2 z1 z2 ts) (BitVec.ofInt 64 (sizeW z1 z2 ts)).toNat) 0 sz d7 av t o r fl tg fu := by
  have hpos : 1 ≤ sizeW z1 z2 ts := sizeW_pos z1 z2 hz1 hz2 ts hne
  have H11 : ∀ d7' : BitVec 64, TWv NewArgv call s1 s2 La Lc L1 L2 fa f1 f2
      (vOfP (joinW s1 s2 f1 f2 z1 z2 ts) (BitVec.ofInt 64 (sizeW z1 z2 ts)).toNat)
      (hOfP call fu (joinW s1 s2 f1 f2 z1 z2 ts) (BitVec.ofInt 64 (sizeW z1 z2 ts)).toNat) 11
      (BitVec.ofInt 64 (sizeW z1 z2 ts)) d7' 1 0 0 0 false 0 fu := by
    intro d7'
    have H : TVwg NewArgv call s1 s2 La Lc L1 L2 fa f1 f2
        (vOfP (joinW s1 s2 f1 f2 z1 z2 ts) (BitVec.ofInt 64 (sizeW z1 z2 ts)).toNat)
        (hOfP call fu (joinW s1 s2 f1 f2 z1 z2 ts) (BitVec.ofInt 64 (sizeW z1 z2 ts)).toNat) 11
        (BitVec.ofInt 64 (sizeW z1 z2 ts)) d7' 1 0 0 0 0 false (put call [] fu) :=
      w11V (BitVec.ofInt 64 (sizeW z1 z2 ts)) d7' hsz hbyte1 hbyte2 z1 z2 hz1 hz1L hzz1 hnz1 hz2 hz2L hzz2 hnz2 0 false
        ts 1 0 0 0 [] hT (by omega) (by omega) (by simp) (Int.le_refl 0) (by omega) (fun h => absurd h hne)
        (List.nil_append _)
    rw [put_nil] at H
    exact H
  have H7 : ∀ (d7' : BitVec 64) (av' : Int), TWv NewArgv call s1 s2 La Lc L1 L2 fa f1 f2
      (vOfP (joinW s1 s2 f1 f2 z1 z2 ts) (BitVec.ofInt 64 (sizeW z1 z2 ts)).toNat)
      (hOfP call fu (joinW s1 s2 f1 f2 z1 z2 ts) (BitVec.ofInt 64 (sizeW z1 z2 ts)).toNat) 7
      (BitVec.ofInt 64 (0 + sizeW z1 z2 ts)) d7' av' 0 0 0 false 0 fu := by
    intro d7' av'
    rw [Int.zero_add]
    exact w7V _ _ (sizeW z1 z2 ts) (ofInt64_ne0 hpos hNlt) (by omega) d7' av' 0 0 0 false 0 fu (H11 d7')
  unfold TWv; refine goWv 0 rfl rfl rfl ?_; vrunVW4 FatWv_subst
  exact jWv (w1V _ _ 0 0 0 false 0 fu hbyte1 hbyte2 z1 z2 hz1 hz1L hz1_63 hzz1 hnz1 hz2 hz2L hz2_63 hzz2 hnz2
    ts 0 _ _ 1 hT (by omega) (by omega) ofNat0_ofInt0 H7) rfl rfl

end

end Brownfield.WV

#print axioms Brownfield.WV.ofInt64_ne0
#print axioms Brownfield.WV.sizeW_pos
#print axioms Brownfield.WV.ofNat0_ofInt0
#print axioms Brownfield.WV.w3V1
#print axioms Brownfield.WV.w3V2
#print axioms Brownfield.WV.w1V
#print axioms Brownfield.WV.w7V
#print axioms Brownfield.WV.w0V
