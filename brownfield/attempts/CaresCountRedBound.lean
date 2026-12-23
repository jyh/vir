/-
  STATUS-vir row 709 step 6, S6b (PREDICTIONS-CARES-COUNT-VALUE): p1's COUNT, c-ares 1.11.0's cares_count (`int len`;
  object-CARES/cares_count.c), over T's UNMODIFIED --movechk term (TL_cares_count_mc.lean). From name's first zero at z (NoZ)
  and the DOMAIN cntK < 2^31 (its `len++` is `chk addNsw .w32`), it returns cntK: 1, plus one per byte with an escape pair
  counted once (lc), plus one unless the name is empty or its last byte is '.'. The skeleton is GreenCaresSafe's template;
  the default and the entry are spliced by tools/splice_default.py and tools/splice_entry.py, never typed.
-/
import Brownfield.GreenCaresP1V1
import Brownfield.TL_cares_count_mc
import Brownfield.RefuteUnesc
import Brownfield.CaresWit

namespace Brownfield.CK
open VIRC VIRL1 VIRL2
open Brownfield.SL (NoZ sext8_ne sext8_eq not_dec_true)
open Brownfield.SU (bsR bsR_succ bsR_end byt rd_bs dec_false)
open Brownfield.CS (bv32 rd_dot)
open Brownfield.CP (add1_32)

def DlK : Tm₂ := raiseT tl_cares_count_mc_body
def FatK : Atom₂ := .fix tunit tunit DlK

/-- T's dispatcher for cares_count is a `chain` of 10 tested blocks and a default (kernel-checked, every tag). -/
theorem ck_chain : tl_cares_count_mc_body =
    chain 0 (splitN 64 tl_cares_count_mc_body).1 (splitN 64 tl_cares_count_mc_body).2 := rfl
example : (splitN 64 tl_cares_count_mc_body).1.length = 10 := rfl

/-- Block 10, `return len`, is the chain's default (spliced by tools/splice_default.py, never typed). -/
def dRetK : Code := (.ret (.fst (.snd (.var 0))))
theorem ck_default : (splitN 64 tl_cares_count_mc_body).2 = dRetK := rfl

theorem FatK_subst (k : Nat) (v : Atom₂) : Atom.subst FatK k v = FatK :=
  Atom.subst_wfB FatK v (n := 0) rfl (Nat.zero_le k)

/-- T's state: the tag, len (`bits 32`), p's offset in name, name's capability, and T's trailing 0. -/
def sK (k : Nat) (ln : BitVec 32) (p w : Int) : Atom₂ :=
  .pair (.const (.int k)) (.pair (bv32 ln) (.pair (.const (.int p)) (.pair (.const (.cap w)) (.const (.int 0)))))

/-- The value postcondition: the result is the i32 word R, and name is unchanged. -/
def PostK (name : Int) (Ln : Nat) (fn : Int → Int) (R : BitVec 32) : Atom₂ → Assn :=
  fun v σ => v = bv32 R ∧ RegionAt name Ln fn σ

/-- The triple from block k's entry. -/
def TK (name : Int) (Ln : Nat) (fn : Int → Int) (R : BitVec 32) (k : Nat) (ln : BitVec 32) (p : Int) : Prop :=
  Triple (RegionAt name Ln fn) (.app FatK (sK k ln p name)) (PostK name Ln fn R)

theorem goK {P : Assn} {Q : Atom₂ → Assn} {a v : Atom₂} {c : Code} (t : Nat) (ha : Atom.eval a = some v)
    (hv : Atom.eval (.fst (Atom.subst v 0 FatK)) = some (.const (.int t)))
    (hb : (splitN 64 tl_cares_count_mc_body).1[t]? = some c)
    (h : Triple P (((raiseT c).subst 0 v).subst 0 FatK) Q) : Triple P (.app FatK a) Q :=
  enter t ck_chain ha hv hb h

theorem goRK {P : Assn} {Q : Atom₂ → Assn} {a v : Atom₂} (ha : Atom.eval a = some v)
    (hv : Atom.eval (.fst (Atom.subst v 0 FatK)) = some (.const (.int 10)))
    (h : Triple P (((raiseT dRetK).subst 0 v).subst 0 FatK) Q) : Triple P (.app FatK a) Q := by
  rw [← ck_default] at h
  exact enter_default 10 ck_chain ha hv rfl h

theorem jK {P : Assn} {Q : Atom₂ → Assn} {a a' v : Atom₂} (h : Triple P (.app FatK a') Q)
    (ha : Atom.eval a = some v) (ha' : Atom.eval a' = some v) : Triple P (.app FatK a) Q :=
  jump_congr h ha ha'

/-! ## The spec -/

/-- The bytes counted with an escape pair (a backslash, then any byte) as ONE, as cares_count's loop counts them. -/
def lc : List Nat → Nat
  | [] => 0
  | [_] => 1
  | b :: c :: r => if b = 92 then 1 + lc r else 1 + lc (c :: r)

/-- cares_count's value on name's bytes before z: 1, then lc, then one more unless the name is empty or its last byte is '.'
  (cares_count.c's `*(p - 1) != '.'`, a raw byte). Checked against cares_native.count_p1 by tools/cares_count_check.py. -/
def cntK (name : Int) (fn : Int → Int) (z : Int) : Nat :=
  1 + lc (bsR name fn z 0) + (if 0 < z ∧ byt name fn (z - 1) ≠ 46 then 1 else 0)

/-- Helper 1: a byte that is not a backslash counts one. -/
theorem lc_cons_ne {b : Nat} (h : b ≠ 92) (r : List Nat) : lc (b :: r) = 1 + lc r := by
  cases r <;> simp [lc, h]

/-- Helper 2: an escape pair counts one. -/
theorem lc_esc (c : Nat) (r : List Nat) : lc (92 :: c :: r) = 1 + lc r := by
  simp [lc]

/-! ## The blocks -/

section
variable (name : Int) (Ln : Nat) (fn : Int → Int)

/-- Block 10 (the default): `ret len`. -/
theorem k10 (ln : BitVec 32) (p : Int) : TK name Ln fn ln 10 ln p := by
  unfold TK; refine goRK rfl rfl ?_; unfold dRetK
  vrunV FatK_subst; exact ret_rule' rfl (fun _ h => ⟨rfl, h⟩)

/-- Block 9: `len++` (`chk addNsw .w32`, no overflow below 2^31 − 1), then block 10. -/
theorem k9 (c : Nat) (p : Int) (hc : c + 1 < 2147483648) :
    TK name Ln fn (BitVec.ofNat 32 (c + 1)) 9 (BitVec.ofNat 32 c) p := by
  unfold TK; refine goK 9 rfl rfl rfl ?_; vnorm FatK_subst
  refine mopR (vs := [.const (.bits .w32 (BitVec.ofNat 32 c)), .const (.bits .w32 (BitVec.ofNat Width.w32.n 1))])
    (c := .bits .w32 (BitVec.ofNat 32 (c + 1))) rfl
    (by rw [constsOf_two, Option.bind_some]; exact add1_32 hc) ?_
  vrunV FatK_subst
  exact jK (k10 name Ln fn _ _) rfl rfl

/-- Block 8 at p = z ≥ 1: the last byte is read; not '.' → block 9, '.' → block 10. -/
theorem k8 (C : Nat) (z : Int) (R : BitVec 32) (hz1 : 1 ≤ z) (hzL : z < (Ln : Int))
    (H9 : byt name fn (z - 1) ≠ 46 → TK name Ln fn R 9 (BitVec.ofNat 32 C) z)
    (H10 : byt name fn (z - 1) = 46 → TK name Ln fn R 10 (BitVec.ofNat 32 C) z) :
    TK name Ln fn R 8 (BitVec.ofNat 32 C) z := by
  unfold TK; refine goK 8 rfl rfl rfl ?_; vrunV FatK_subst
  refine ite_cases rfl rfl (fun hc => ?_) (fun hc => ?_)
  · have hn : ¬ (BitVec.signExtend 32 (BitVec.ofInt 8 (fn (name + (z - 1)))) = 46#32) := not_dec_true hc
    have h46 : byt name fn (z - 1) ≠ 46 := fun h => hn (of_decide_eq_true ((rd_dot _).trans (decide_eq_true h)))
    exact jK (H9 h46) rfl rfl
  · have h46 : byt name fn (z - 1) = 46 :=
      of_decide_eq_true ((rd_dot _).symm.trans (decide_eq_true (dec_false hc)))
    exact jK (H10 h46) rfl rfl

/-- Block 7 at p = z: name[0] is read; nonzero → block 8 (so z ≥ 1), zero → block 10 (so z = 0, by NoZ). -/
theorem k7 (C : Nat) (z : Int) (R : BitVec 32) (hz0 : 0 ≤ z) (hzL : z < (Ln : Int))
    (hzero : BitVec.ofInt 8 (fn (name + z)) = 0) (hnz : NoZ name fn z)
    (H8 : 1 ≤ z → TK name Ln fn R 8 (BitVec.ofNat 32 C) z)
    (H10 : z = 0 → TK name Ln fn R 10 (BitVec.ofNat 32 C) z) :
    TK name Ln fn R 7 (BitVec.ofNat 32 C) z := by
  have h0L : (0 : Int) < Ln := by omega
  unfold TK; refine goK 7 rfl rfl rfl ?_; vrunV FatK_subst
  refine ite_cases rfl rfl (fun hc => ?_) (fun hc => ?_)
  · have hb : BitVec.ofInt 8 (fn (name + 0)) ≠ 0 := sext8_ne (not_dec_true hc)
    have hz1 : 1 ≤ z := by
      rcases Int.lt_or_eq_of_le hz0 with h | h
      · omega
      · exfalso; subst h; exact hb hzero
    exact jK (H8 hz1) rfl rfl
  · have hb : BitVec.ofInt 8 (fn (name + 0)) = 0 := sext8_eq (dec_false hc)
    have hz : z = 0 := by
      rcases Int.lt_or_eq_of_le hz0 with h | h
      · exact absurd hb (hnz 0 (Int.le_refl 0) h)
      · exact h.symm
    exact jK (H10 hz) rfl rfl

/-- The COUNT loop at block 1 by strong induction on z − p, len = ofNat 32 c: c + lc (bsR p) = C. Its exit (block 1 false: a
  zero at p, so p = z by NoZ) is the premise H7, at len = C. -/
theorem k1 (z : Int) (hzL : z < (Ln : Int)) (hz0 : BitVec.ofInt 8 (fn (name + z)) = 0) (hnz : NoZ name fn z) (C : Nat)
    (hC31 : C < 2147483648) (R : BitVec 32) (H7 : TK name Ln fn R 7 (BitVec.ofNat 32 C) z) :
    ∀ (k : Nat) (ln : BitVec 32) (c : Nat) (p : Int), k = (z - p).toNat → 0 ≤ p → p ≤ z →
      ln = BitVec.ofNat 32 c → c + lc (bsR name fn z p) = C → TK name Ln fn R 1 ln p := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro ln c p hk hp hpz hln hC
    subst hln
    have hpL : p < (Ln : Int) := by omega
    unfold TK; refine goK 1 rfl rfl rfl ?_; vrunV FatK_subst
    refine ite_cases rfl rfl (fun hc => ?_) (fun hc => ?_)
    · -- name[p] ≠ 0: p < z
      have hb : BitVec.ofInt 8 (fn (name + p)) ≠ 0 := not_dec_true hc
      have hpz' : p < z := by
        rcases Int.lt_or_eq_of_le hpz with h | h
        · exact h
        · exfalso; rw [h] at hb; exact hb hz0
      have hr := bsR_succ name fn z p hpz'
      -- blocks 5 (len++) and 6 (p++, with movechk's probe) from p' (p, or p + 1 after an escape), back to block 1
      have H5 : ∀ (p' : Int), p ≤ p' → p' < z → c + 1 + lc (bsR name fn z (p' + 1)) = C →
          TK name Ln fn R 5 (BitVec.ofNat 32 c) p' := fun p' h1 h2 hC' => by
        have hp'L : p' < (Ln : Int) := by omega
        unfold TK; refine goK 5 rfl rfl rfl ?_; vnorm FatK_subst
        refine mopR (vs := [.const (.bits .w32 (BitVec.ofNat 32 c)), .const (.bits .w32 (BitVec.ofNat Width.w32.n 1))])
          (c := .bits .w32 (BitVec.ofNat 32 (c + 1))) rfl
          (by rw [constsOf_two, Option.bind_some]; exact add1_32 (by clear hC31; omega)) ?_
        vrunV FatK_subst
        refine goK 6 rfl rfl rfl ?_; vrunV FatK_subst
        exact jK (ih _ (by omega) _ (c + 1) (p' + 1) rfl (by omega) (by omega) rfl hC') rfl rfl
      refine goK 2 rfl rfl rfl ?_; vrunV FatK_subst
      refine ite_cases rfl rfl (fun hc2 => ?_) (fun hc2 => ?_)
      · -- a backslash
        have h92 : byt name fn p = 92 := of_decide_eq_true ((rd_bs _).symm.trans hc2)
        refine goK 3 rfl rfl rfl ?_; vrunV FatK_subst
        refine ite_cases rfl rfl (fun hc3 => ?_) (fun hc3 => ?_)
        · -- an escape: p + 1 < z; block 4 moves p to p + 1, and the pair counts one
          have hb1 : BitVec.ofInt 8 (fn (name + (p + 1))) ≠ 0 := sext8_ne (not_dec_true hc3)
          have hp1z : p + 1 < z := by
            rcases Int.lt_or_eq_of_le (show p + 1 ≤ z by omega) with h | h
            · exact h
            · exfalso; rw [h] at hb1; exact hb1 hz0
          have hr1 := bsR_succ name fn z (p + 1) hp1z
          rw [hr, h92, hr1, lc_esc] at hC
          refine goK 4 rfl rfl rfl ?_; vrunV FatK_subst
          exact jK (H5 (p + 1) (by omega) hp1z (by omega)) rfl rfl
        · -- a final backslash: p + 1 = z, counted alone
          have hz1 : BitVec.ofInt 8 (fn (name + (p + 1))) = 0 := sext8_eq (dec_false hc3)
          have hL1 : p + 1 = z := by
            rcases Int.lt_or_eq_of_le (show p + 1 ≤ z by omega) with h | h
            · exact absurd hz1 (hnz (p + 1) (by omega) h)
            · exact h
          rw [hr, h92, hL1, bsR_end] at hC
          simp only [lc] at hC
          exact jK (H5 p (Int.le_refl p) hpz' (by rw [hL1, bsR_end]; simp only [lc]; omega)) rfl rfl
      · -- not a backslash: it counts one
        have h92 : byt name fn p ≠ 92 := of_decide_eq_false ((rd_bs _).symm.trans hc2)
        rw [hr, lc_cons_ne h92] at hC
        exact jK (H5 p (Int.le_refl p) hpz' (by omega)) rfl rfl
    · -- name[p] = 0: p = z by NoZ; the exit H7
      have hz : BitVec.ofInt 8 (fn (name + p)) = 0 := dec_false hc
      have hpe : p = z := by
        rcases Int.lt_or_eq_of_le hpz with h | h
        · exact absurd hz (hnz p hp h)
        · exact h
      subst hpe
      rw [bsR_end] at hC
      simp only [lc, Nat.add_zero] at hC
      subst hC
      exact jK H7 rfl rfl

end

/-- The lifted program: T's term for `cares_count(name)`. -/
def eCount (name : Int) : Tm₂ := raiseT (tl_cares_count_mc name)

/-- The entry with the dispatcher's fix atom FOLDED as `FatK` (spliced by tools/splice_entry.py, never typed). -/
theorem eCount_eq (name : Int) : eCount name =
    .app FatK (.pair (.const (.int 0)) (.pair (.const (.bits .w32 (BitVec.ofNat Width.w32.n 0))) (.pair (.const (.int 0)) (.pair (.const (.cap name)) (.const (.int 0)))))) := rfl

/-- SK1: p1's count's VALUE at L2 over T's `--movechk` term. From name's FIRST zero at z (NoZ) and the domain cntK < 2^31,
  the run returns the i32 word cntK, name unchanged. -/
theorem cares_count_value (name z : Int) (Ln : Nat) (fn : Int → Int)
    (hz0 : 0 ≤ z) (hzL : z < (Ln : Int)) (hzero : BitVec.ofInt 8 (fn (name + z)) = 0) (hnz : NoZ name fn z)
    (hK : cntK name fn z < 2 ^ 31) :
    Triple (RegionAt name Ln fn) (eCount name) (PostK name Ln fn (BitVec.ofNat 32 (cntK name fn z))) := by
  have hK' : cntK name fn z < 2147483648 := hK
  unfold cntK at hK'
  rw [eCount_eq]
  refine goK 0 rfl rfl rfl ?_; vrunV FatK_subst
  -- block 0: len := 1, p := 0; the loop with C = 1 + lc s; then block 7 at p = z
  refine jK (k1 name Ln fn z hzL hzero hnz (1 + lc (bsR name fn z 0)) (by omega) _ ?_ _ _ 1 0 rfl (Int.le_refl 0) hz0
    rfl rfl) rfl rfl
  refine k7 name Ln fn _ z _ hz0 hzL hzero hnz (fun hz1 => ?_) (fun hz => ?_)
  · refine k8 name Ln fn _ z _ hz1 hzL (fun h46 => ?_) (fun h46 => ?_)
    · -- the last byte is not '.': one more (block 9)
      have he : cntK name fn z = 1 + lc (bsR name fn z 0) + 1 := by
        unfold cntK; simp [h46, show 0 < z by omega]
      rw [he]
      exact k9 name Ln fn _ z (by simp [h46, show 0 < z by omega] at hK'; omega)
    · -- the last byte is '.': no more (block 10)
      have he : cntK name fn z = 1 + lc (bsR name fn z 0) := by
        unfold cntK; simp [h46]
      rw [he]; exact k10 name Ln fn _ z
  · -- the name is empty: no more (block 10)
    have he : cntK name fn z = 1 + lc (bsR name fn z 0) := by
      unfold cntK; simp [hz]
    rw [he]; exact k10 name Ln fn _ z

/-! ## SK6: the closed control at the census witness `\.` (a BUG name) -/

open Brownfield.SR (byteF)
open Brownfield.CR (bC zC LqC)

/-- Its count is LqC = 2, as T's interpreter gave it in step 3 (RefuteCares.roomsC): one short of the 3 bytes written. -/
example : cntK 0 (byteF bC) zC = LqC := by decide

/-- The claim instantiates at `\.` with every hypothesis proved here. -/
example := cares_count_value 0 zC bC.length (byteF bC) (by decide) (by decide) (by decide)
  (fun j h0 h2 => by
    have hj : j = 0 ∨ j = 1 := by have : zC = 2 := rfl; omega
    rcases hj with rfl | rfl <;> decide)
  (by decide)

end Brownfield.CK

#print axioms Brownfield.CK.k1
#print axioms Brownfield.CK.cares_count_value
