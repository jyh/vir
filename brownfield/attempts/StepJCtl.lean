/-
  STATUS-vir row 736 CONTROL (PREDICTIONS-STEPJ SJ2): row 734's two hand-stepped proofs re-proved by the EXTENDED steppers, no hand step
  for the poison statement: GreenCaresSizeCvJ's z1 (vrunVJ; its two byte facts kept in context) and SrcZj's z1B (vrunRSNJ).
-/
import Brownfield.S2B.StepJ
import Brownfield.S2B.SrcZj

namespace Brownfield.ZJ
open VIRC VIRL1 VIRL2
open Brownfield.SL (NoZ not_dec_true)
open Brownfield.SU (bv dec_false)
open Brownfield.CZ (PostZ dRetZ sZ)

section
variable (name : Int) (Ln : Nat) (fn : Int → Int)

theorem z1_ctl (z : Int) (hzL : z < (Ln : Int)) (hz63 : z < 2 ^ 63) (hz0 : BitVec.ofInt 8 (fn (name + z)) = 0)
    (hnz : NoZ name fn z)
    (hbyte : ∀ j, 0 ≤ j → j < (Ln : Int) → 0 ≤ fn (name + j) ∧ fn (name + j) ≤ 255) :
    ∀ (k : Nat) (n : BitVec 64) (c : Int), k = (z - c).toNat → 0 ≤ c → c ≤ z → n = BitVec.ofInt 64 c →
      TZj name Ln fn (BitVec.ofInt 64 (z + 2)) 1 n := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro n c hk hc0 hcz hn
    subst hn
    have hcL : c < (Ln : Int) := by omega
    unfold TZj; refine goZj 1 rfl rfl rfl ?_; vnorm FatZj_subst
    -- `toIntS n`: c is in the i64 range (z < 2^63)
    refine mopR (vs := [bv (BitVec.ofInt 64 c)]) (c := .int c) rfl
      (by rw [bv, constsOf_one, Option.bind_some]
          exact toIntS64 (by omega) (by have h63 : z < 9223372036854775808 := hz63; omega)) ?_
    -- row 734, the poison statement after the load: name[c] is a byte (hbyte), so its test takes `ret 0` and the load at −1
    -- never runs; both forms of the cell's address are in context for vrunV.
    have hbc : 0 ≤ fn (name + c) ∧ fn (name + c) ≤ 255 := hbyte c hc0 hcL
    have hbc' : 0 ≤ fn (name + (0 + c)) ∧ fn (name + (0 + c)) ≤ 255 := by simpa only [Int.zero_add] using hbc
    vrunVJ FatZj_subst
    refine ite_cases rfl rfl (fun hc => ?_) (fun hc => ?_)
    · -- name[c] ≠ 0: c < z (byte z is 0); block 2 (n++), then block 1 at c + 1
      have hb : BitVec.ofInt Width.w8.n (fn (name + c)) ≠ 0#Width.w8.n := by
        have h := not_dec_true hc
        simpa only [Int.zero_add] using h
      have hcz' : c < z := by
        rcases Int.lt_or_eq_of_le hcz with h | h
        · exact h
        · exfalso; rw [h] at hb; exact hb hz0
      refine goZj 2 rfl rfl rfl ?_; vrunVJ FatZj_subst
      exact jZj (ih _ (by omega) _ (c + 1) rfl (by omega) (by omega) (by rw [BitVec.ofInt_add]; rfl)) rfl rfl
    · -- name[c] = 0: c = z by NoZ; block 3
      have hz : BitVec.ofInt Width.w8.n (fn (name + c)) = 0#Width.w8.n := by
        have h := dec_false hc
        simpa only [Int.zero_add] using h
      have hce : c = z := by
        rcases Int.lt_or_eq_of_le hcz with h | h
        · exact absurd hz (hnz c hc0 h)
        · exact h
      subst hce
      exact jZj (z3 name Ln fn c) rfl rfl

end

end Brownfield.ZJ

namespace Brownfield.SRCZJ
open VIRC VIRL1 VIRL2 Brownfield Brownfield.SR Brownfield.SRS Brownfield.SRN Brownfield.ZJ
open Brownfield.CZ (sZ dRetZ)
open Brownfield.SU (bv)

section
variable (R : Finmap (fun _ : Int => Nat)) (name : Int) (Ln : Nat) (hf : R.lookup name = some Ln) (hLn : Ln ≤ 2 ^ 60)
include hf hLn

theorem z1B_ctl (c : Int) (h0 : 0 ≤ c) (hcL : c ≤ (Ln : Int))
    (H2 : c < (Ln : Int) → SRZ R name 2 (BitVec.ofInt 64 c)) : SRZ R name 1 (BitVec.ofInt 64 c) := by
  intro σ hσ
  have h60 : Ln ≤ 1152921504606846976 := hLn
  refine goR 1 rfl rfl rfl ?_; vnorm FatZj_subst
  refine srcR_mop (vs := [bv (BitVec.ofInt 64 c)]) (c := .int c) rfl
    (by rw [bv, constsOf_one, Option.bind_some]; exact toIntS64 (by omega) (by omega)) (inRL_of_noPrim rfl) ?_
  vrunRSNJ FatZj_subst
  all_goals first
    | exact jR (H2 (by omega) _ (by assumption)) rfl rfl
    | exact jR (z3R R name Ln hf hLn _ _ (by assumption)) rfl rfl

end

end Brownfield.SRCZJ

#print axioms Brownfield.ZJ.z1_ctl
#print axioms Brownfield.SRCZJ.z1B_ctl
