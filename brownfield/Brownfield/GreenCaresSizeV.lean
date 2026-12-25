/-
  STATUS-vir row 709 step 6, S6a (PREDICTIONS-CARES-SIZE-VALUE): p2's SIZE function, c-ares 1.12.0's `strlen(name) + 2`
  (object-CARES/cares_size_fixed.c, D5), over T's UNMODIFIED --movechk term (TL_cares_size_fixed_mc.lean). From name's first zero
  at z (NoZ) and z < 2^63 (block 1 indexes name by `toIntS n`), it returns the word ofInt 64 (z + 2), name unchanged.
  The skeleton is GreenCaresSafe's template; the default and the entry are spliced by tools/splice_default.py and
  tools/splice_entry.py, never typed.
-/
import Brownfield.GreenCaresSafe
import Brownfield.GreenUnescV1
import Brownfield.TL_cares_size_fixed_mc
import Brownfield.RefuteUnesc
import Brownfield.CaresWit

namespace Brownfield.CZ
open VIRC VIRL1 VIRL2
open Brownfield.SL (NoZ not_dec_true)
open Brownfield.SU (bv dec_false)

def DlZ : Tm₂ := raiseT tl_cares_size_fixed_mc_body
def FatZ : Atom₂ := .fix tunit tunit DlZ

/-- T's dispatcher for cares_size_fixed is a `chain` of 3 tested blocks and a default (kernel-checked, every tag). -/
theorem cz_chain : tl_cares_size_fixed_mc_body =
    chain 0 (splitN 64 tl_cares_size_fixed_mc_body).1 (splitN 64 tl_cares_size_fixed_mc_body).2 := rfl
example : (splitN 64 tl_cares_size_fixed_mc_body).1.length = 3 := rfl

/-- Block 3, `return n + 2`, is the chain's default (spliced by tools/splice_default.py, never typed). -/
def dRetZ : Code := (.letOp (.m (.bin .add .w64)) [(.fst (.snd (.var 0))), (.const (.bits .w64 (BitVec.ofNat Width.w64.n 2)))] (.ret (.var 0)))
theorem cz_default : (splitN 64 tl_cares_size_fixed_mc_body).2 = dRetZ := rfl

theorem FatZ_subst (k : Nat) (v : Atom₂) : Atom.subst FatZ k v = FatZ :=
  Atom.subst_wfB FatZ v (n := 0) rfl (Nat.zero_le k)

/-- T's state: the tag, n (`bits 64`), name's capability, and T's trailing 0. -/
def sZ (k : Nat) (n : BitVec 64) (w : Int) : Atom₂ :=
  .pair (.const (.int k)) (.pair (bv n) (.pair (.const (.cap w)) (.const (.int 0))))

/-- The value postcondition: the result is the word R, and name is unchanged. -/
def PostZ (name : Int) (Ln : Nat) (fn : Int → Int) (R : BitVec 64) : Atom₂ → Assn :=
  fun v σ => v = bv R ∧ RegionAt name Ln fn σ

/-- The triple from block k's entry. -/
def TZ (name : Int) (Ln : Nat) (fn : Int → Int) (R : BitVec 64) (k : Nat) (n : BitVec 64) : Prop :=
  Triple (RegionAt name Ln fn) (.app FatZ (sZ k n name)) (PostZ name Ln fn R)

theorem goZ {P : Assn} {Q : Atom₂ → Assn} {a v : Atom₂} {c : Code} (t : Nat) (ha : Atom.eval a = some v)
    (hv : Atom.eval (.fst (Atom.subst v 0 FatZ)) = some (.const (.int t)))
    (hb : (splitN 64 tl_cares_size_fixed_mc_body).1[t]? = some c)
    (h : Triple P (((raiseT c).subst 0 v).subst 0 FatZ) Q) : Triple P (.app FatZ a) Q :=
  enter t cz_chain ha hv hb h

theorem goRZ {P : Assn} {Q : Atom₂ → Assn} {a v : Atom₂} (ha : Atom.eval a = some v)
    (hv : Atom.eval (.fst (Atom.subst v 0 FatZ)) = some (.const (.int 3)))
    (h : Triple P (((raiseT dRetZ).subst 0 v).subst 0 FatZ) Q) : Triple P (.app FatZ a) Q := by
  rw [← cz_default] at h
  exact enter_default 3 cz_chain ha hv rfl h

theorem jZ {P : Assn} {Q : Atom₂ → Assn} {a a' v : Atom₂} (h : Triple P (.app FatZ a') Q)
    (ha : Atom.eval a = some v) (ha' : Atom.eval a' = some v) : Triple P (.app FatZ a) Q :=
  jump_congr h ha ha'

section
variable (name : Int) (Ln : Nat) (fn : Int → Int)

/-- Block 3 (the default): `ret (n + 2)` at n = ofInt 64 c. -/
theorem z3 (c : Int) : TZ name Ln fn (BitVec.ofInt 64 (c + 2)) 3 (BitVec.ofInt 64 c) := by
  unfold TZ; refine goRZ rfl rfl ?_; unfold dRetZ
  vrunV FatZ_subst
  exact ret_rule' rfl (fun _ h => ⟨by rw [BitVec.ofInt_add]; rfl, h⟩)

/-- The loop at block 1 by strong induction on z − c, n = ofInt 64 c: name's bytes before z are nonzero (NoZ), so the loop
  steps c up to z, and at z (the zero) it leaves for block 3. -/
theorem z1 (z : Int) (hzL : z < (Ln : Int)) (hz63 : z < 2 ^ 63) (hz0 : BitVec.ofInt 8 (fn (name + z)) = 0)
    (hnz : NoZ name fn z) :
    ∀ (k : Nat) (n : BitVec 64) (c : Int), k = (z - c).toNat → 0 ≤ c → c ≤ z → n = BitVec.ofInt 64 c →
      TZ name Ln fn (BitVec.ofInt 64 (z + 2)) 1 n := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro n c hk hc0 hcz hn
    subst hn
    have hcL : c < (Ln : Int) := by omega
    unfold TZ; refine goZ 1 rfl rfl rfl ?_; vnorm FatZ_subst
    -- `toIntS n`: c is in the i64 range (z < 2^63)
    refine mopR (vs := [bv (BitVec.ofInt 64 c)]) (c := .int c) rfl
      (by rw [bv, constsOf_one, Option.bind_some]
          exact toIntS64 (by omega) (by have h63 : z < 9223372036854775808 := hz63; omega)) ?_
    vrunV FatZ_subst
    refine ite_cases rfl rfl (fun hc => ?_) (fun hc => ?_)
    · -- name[c] ≠ 0: c < z (byte z is 0); block 2 (n++), then block 1 at c + 1
      have hb : BitVec.ofInt Width.w8.n (fn (name + c)) ≠ 0#Width.w8.n := by
        have h := not_dec_true hc
        simpa only [Int.zero_add] using h
      have hcz' : c < z := by
        rcases Int.lt_or_eq_of_le hcz with h | h
        · exact h
        · exfalso; rw [h] at hb; exact hb hz0
      refine goZ 2 rfl rfl rfl ?_; vrunV FatZ_subst
      exact jZ (ih _ (by omega) _ (c + 1) rfl (by omega) (by omega) (by rw [BitVec.ofInt_add]; rfl)) rfl rfl
    · -- name[c] = 0: c = z by NoZ; block 3
      have hz : BitVec.ofInt Width.w8.n (fn (name + c)) = 0#Width.w8.n := by
        have h := dec_false hc
        simpa only [Int.zero_add] using h
      have hce : c = z := by
        rcases Int.lt_or_eq_of_le hcz with h | h
        · exact absurd hz (hnz c hc0 h)
        · exact h
      subst hce
      exact jZ (z3 name Ln fn c) rfl rfl

end

/-- The lifted program: T's term for `cares_size_fixed(name)`. -/
def eSize (name : Int) : Tm₂ := raiseT (tl_cares_size_fixed_mc name)

/-- The entry with the dispatcher's fix atom FOLDED as `FatZ` (spliced by tools/splice_entry.py, never typed). -/
theorem eSize_eq (name : Int) : eSize name =
    .app FatZ (.pair (.const (.int 0)) (.pair (.const (.bits .w64 (BitVec.ofNat Width.w64.n 0))) (.pair (.const (.cap name)) (.const (.int 0))))) := rfl

/-- SZ1: p2's size function's VALUE at L2 over T's `--movechk` term. From name's FIRST zero at z (NoZ) and z < 2^63, the run
  returns the word ofInt 64 (z + 2) (strlen + 2), name unchanged. -/
theorem cares_size_value (name z : Int) (Ln : Nat) (fn : Int → Int)
    (hz0 : 0 ≤ z) (hzL : z < (Ln : Int)) (hzero : BitVec.ofInt 8 (fn (name + z)) = 0) (hnz : NoZ name fn z)
    (hz63 : z < 2 ^ 63) :
    Triple (RegionAt name Ln fn) (eSize name) (PostZ name Ln fn (BitVec.ofInt 64 (z + 2))) := by
  rw [eSize_eq]
  refine goZ 0 rfl rfl rfl ?_; vrunV FatZ_subst
  exact jZ (z1 name Ln fn z hzL hz63 hzero hnz _ _ 0 rfl (Int.le_refl 0) hz0 rfl) rfl rfl

/-! ## SZ6: the closed control at the census witness `\.` -/

open Brownfield.SR (byteF)
open Brownfield.CR (bC zC LpC)

/-- Its value is LpC = 4, as T's interpreter gave it in step 3 (RefuteCares.roomsC). -/
example : BitVec.ofInt 64 (zC + 2) = BitVec.ofNat 64 LpC := by decide

/-- The claim instantiates at `\.` with every hypothesis proved here. -/
example := cares_size_value 0 zC bC.length (byteF bC) (by decide) (by decide) (by decide)
  (fun j h0 h2 => by
    have hj : j = 0 ∨ j = 1 := by have : zC = 2 := rfl; omega
    rcases hj with rfl | rfl <;> decide)
  (by decide)

end Brownfield.CZ

#print axioms Brownfield.CZ.z1
#print axioms Brownfield.CZ.cares_size_value
