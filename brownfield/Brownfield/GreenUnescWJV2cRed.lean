/-
  STATUS-vir row 823 S3b-2 (PREDICTIONS-UNESC-W-S3B2; written BY HAND): the RED file. Two single-change mutants of
  GreenUnescWJV2c's lemmas:
  - `w1_nil_plus1`: w1V's end case (the zero at av) claimed to reach block 7 with size acc + 1, not acc;
  - `w3V1_tag2`: w3V1 with NewArgv's cell at av holding the tag 2: the dispatch then reads s2, where no range fact holds, so
    the stepper stops before the byte test.
  DECLARED: under --in-tag the caller's pointer array holds TAGS (0 NULL, j the caller's string s_j), not addresses, so
  the program is not byte-for-byte sudo's caller.
-/
import Brownfield.GreenUnescWJV2c

namespace Brownfield.WV
open VIRC VIRL1 VIRL2
open Brownfield.SL (not_dec_true)
open Brownfield.SU (dec_false)
open Brownfield.SD (NoZr)

section
variable {NewArgv call s1 s2 : Int} {La Lc L1 L2 : Nat} {fa f1 f2 : Int → Int}

theorem w1_nil_plus1 (v0 : Atom₂) (hC : Int → Int) (t o r : Int) (fl : Bool) (tg : Int) (g : Int → Int) (acc : Int)
    (d7 : BitVec 64) (av : Int) (hfa : fa (NewArgv + av) = 0) (ha0 : 0 ≤ av) (haL : av < (La : Int))
    (H7 : ∀ (d7' : BitVec 64) (av' : Int), TWv NewArgv call s1 s2 La Lc L1 L2 fa f1 f2 v0 hC 7
      (BitVec.ofInt 64 (acc + 1)) d7' av' t o r fl tg g) :
    TWv NewArgv call s1 s2 La Lc L1 L2 fa f1 f2 v0 hC 1 (BitVec.ofInt 64 acc) d7 av t o r fl tg g := by
  unfold TWv; refine goWv 1 rfl rfl rfl ?_; vrunVW4 FatWv_subst
  exact jWv (H7 _ _) rfl rfl

theorem w3V1_tag2 (v0 : Atom₂) (hC : Int → Int) (sz : BitVec 64) (av t o r : Int) (fl : Bool) (tg : Int) (g : Int → Int)
    (hfa : fa (NewArgv + av) = 2) (ha0 : 0 ≤ av) (haL : av < (La : Int))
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
    refine mopR (vs := [.const (.bits .w64 (BitVec.ofInt 64 c))]) (c := .int c) rfl
      (by rw [constsOf_one, Option.bind_some]; exact toIntS64 (by omega) (by omega)) ?_
    vrunVW4 FatWv_subst
    refine ite_cases rfl rfl (fun hc => ?_) (fun hc => ?_)
    · have hb : BitVec.ofInt Width.w8.n (f1 (s1 + c)) ≠ 0#Width.w8.n := by
        have h := not_dec_true hc
        simpa only [Int.zero_add] using h
      have hcz' : c < z1 := by
        rcases Int.lt_or_eq_of_le hcz with h | h
        · exact h
        · exfalso; rw [h] at hb; exact hb hzz1
      refine goWv 4 rfl rfl rfl ?_; vrunVW4 FatWv_subst
      exact jWv (ih _ (by omega) _ (c + 1) rfl (by omega) (by omega) (by rw [BitVec.ofInt_add]; rfl)) rfl rfl
    · have hz : BitVec.ofInt Width.w8.n (f1 (s1 + c)) = 0#Width.w8.n := by
        have h := dec_false hc
        simpa only [Int.zero_add] using h
      have hce : c = z1 := by
        rcases Int.lt_or_eq_of_le hcz with h | h
        · exact absurd hz (hnz1 c hc0 h)
        · exact h
      subst hce
      exact jWv H5 rfl rfl

end

end Brownfield.WV
