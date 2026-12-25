/-
  STATUS-vir row 543 stage 1 (PREDICTIONS-SUDO-TRIPLE-1): sudo's unescape loop as FIXED in 1.9.5p2 (CVE-2021-3156), narrowed to
  one argument, is memory-safe at L2 over T's UNMODIFIED --movechk term (TL_unesc_fixed_mc.lean, generated). Two regions: from
  LEFT (`RegionAt fr Lf ff`, only loaded) and user_args RIGHT (`RegionAt ua Lu g`, stored; g universally quantified at every
  entry). Two hypotheses: size's size_t reading fits user_args, and from holds a zero byte (the term's `ofInt 8` reading). NO
  sizing equation: the room checks bound to's offset by size, and `from[1] != '\0'` keeps every read at or before from's zero.
-/
import Brownfield.GreenStrlcpy2
import Brownfield.TL_unesc_fixed_mc

namespace Brownfield.SU
open VIRC VIRL1 VIRL2
open Brownfield.SL (NoZ noz_zero noz_succ noz_lt sext8_ne not_dec_true post_ex)

def DlU : Tm₂ := raiseT tl_unesc_fixed_mc_body
def FatU : Atom₂ := .fix tunit tunit DlU

/-- T's dispatcher for unescape_one (fixed) is a `chain` of 14 tested blocks and a default (kernel-checked, every tag). -/
theorem su_chain : tl_unesc_fixed_mc_body =
    chain 0 (splitN 64 tl_unesc_fixed_mc_body).1 (splitN 64 tl_unesc_fixed_mc_body).2 := rfl
example : (splitN 64 tl_unesc_fixed_mc_body).1.length = 14 := rfl

/-- Block 14, `return`, is the chain's default: the nullable retval, NULL as `pair false 0`, else `pair true o`. -/
def uRet : Code := (.ite (.fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.var 0))))))))))
  (.ret (.pair (.const (.bool false)) (.const (.int 0))))
  (.ret (.pair (.const (.bool true)) (.fst (.snd (.snd (.snd (.snd (.snd (.var 0))))))))))
theorem su_default : (splitN 64 tl_unesc_fixed_mc_body).2 = uRet := rfl

theorem FatU_subst (k : Nat) (v : Atom₂) : Atom.subst FatU k v = FatU :=
  Atom.subst_wfB FatU v (n := 0) rfl (Nat.zero_le k)

def bv (x : BitVec 64) : Atom₂ := .const (.bits .w64 x)

/-- T's state: the tag, then [size, size.addr] as `bits 64`, the offsets of to, from.addr and retval, user_args's and from's
  capabilities, and retval's null flag. -/
def sU (k : Nat) (sz sa : BitVec 64) (t o r u f : Int) (fl : Bool) : Atom₂ :=
  .pair (.const (.int k)) (.pair (bv sz) (.pair (bv sa) (.pair (.const (.int t)) (.pair (.const (.int o))
    (.pair (.const (.int r)) (.pair (.const (.cap u)) (.pair (.const (.cap f)) (.pair (.const (.bool fl)) (.const (.int 0))))))))))

/-- The claim's post: from unchanged, user_args holds something, whatever is returned. -/
def PostU (fr ua : Int) (Lf Lu : Nat) (ff : Int → Int) : Atom₂ → Assn :=
  fun _ => RegionAt fr Lf ff ∗ (fun σ => ∃ g, RegionAt ua Lu g σ)

/-- The triple from block k's entry, with user_args's contents g. -/
def TU (fr ua : Int) (Lf Lu : Nat) (ff : Int → Int) (k : Nat) (sz sa : BitVec 64) (t o r : Int) (fl : Bool)
    (g : Int → Int) : Prop :=
  Triple (RegionAt fr Lf ff ∗ RegionAt ua Lu g) (.app FatU (sU k sz sa t o r ua fr fl)) (PostU fr ua Lf Lu ff)

theorem goU {P : Assn} {Q : Atom₂ → Assn} {a v : Atom₂} {c : Code} (t : Nat) (ha : Atom.eval a = some v)
    (hv : Atom.eval (.fst (Atom.subst v 0 FatU)) = some (.const (.int t)))
    (hb : (splitN 64 tl_unesc_fixed_mc_body).1[t]? = some c)
    (h : Triple P (((raiseT c).subst 0 v).subst 0 FatU) Q) : Triple P (.app FatU a) Q :=
  enter t su_chain ha hv hb h

theorem goRU {P : Assn} {Q : Atom₂ → Assn} {a v : Atom₂} (ha : Atom.eval a = some v)
    (hv : Atom.eval (.fst (Atom.subst v 0 FatU)) = some (.const (.int 14)))
    (h : Triple P (((raiseT uRet).subst 0 v).subst 0 FatU) Q) : Triple P (.app FatU a) Q := by
  rw [← su_default] at h
  exact enter_default 14 su_chain ha hv rfl h

theorem jU {P : Assn} {Q : Atom₂ → Assn} {a a' v : Atom₂} (h : Triple P (.app FatU a') Q)
    (ha : Atom.eval a = some v) (ha' : Atom.eval a' = some v) : Triple P (.app FatU a) Q :=
  jump_congr h ha ha'

/-- The room check, `size − (to − user_args) < 1` read unsigned: when it is false and 0 ≤ t ≤ D, then t < D. -/
theorem room_lt {x : BitVec 64} {t : Int} (h0 : 0 ≤ t) (ht : t ≤ x.toNat)
    (hb : BitVec.ult (x - BitVec.ofInt 64 (t - 0)) (BitVec.ofNat 64 1) = false) : t < x.toNat := by
  have hlt := x.isLt
  have htn : (BitVec.ofInt 64 (t - 0)).toNat = t.toNat := by
    rw [BitVec.toNat_ofInt, Int.sub_zero, Int.emod_eq_of_lt h0 (by omega)]
  simp only [BitVec.ult, BitVec.toNat_sub, htn, BitVec.toNat_ofNat, decide_eq_false_iff_not] at hb
  omega

section
variable (fr ua : Int) (Lf Lu : Nat) (ff : Int → Int)

/-- Block 14: the nullable `ret`, both arms into PostU. -/
theorem u14 (sz sa : BitVec 64) (t o r : Int) (fl : Bool) (g : Int → Int) : TU fr ua Lf Lu ff 14 sz sa t o r fl g := by
  unfold TU; refine goRU rfl rfl ?_; unfold uRet
  cases fl
  · vrunV FatU_subst; exact ret_rule' rfl (fun _ h => post_ex h)
  · vrunV FatU_subst; exact ret_rule' rfl (fun _ h => post_ex h)

/-- Blocks 9 and 12: `return NULL;` sets the flag, then block 14. -/
theorem u9 (sz sa : BitVec 64) (t o r : Int) (fl : Bool) (g : Int → Int) : TU fr ua Lf Lu ff 9 sz sa t o r fl g := by
  unfold TU; refine goU 9 rfl rfl rfl ?_; vrunV FatU_subst
  exact jU (u14 fr ua Lf Lu ff _ _ _ _ _ _ g) rfl rfl

theorem u12 (sz sa : BitVec 64) (t o r : Int) (fl : Bool) (g : Int → Int) : TU fr ua Lf Lu ff 12 sz sa t o r fl g := by
  unfold TU; refine goU 12 rfl rfl rfl ?_; vrunV FatU_subst
  exact jU (u14 fr ua Lf Lu ff _ _ _ _ _ _ g) rfl rfl

/-- Block 13: `*to++ = ' '` at t < D ≤ Lu, then `*--to = '\0'` at t (its probe at t − 1 only when t ≠ 0), retval := user_args. -/
theorem u13 (sz sa : BitVec 64) (hsz : sa.toNat ≤ Lu) (t o r : Int) (fl : Bool) (g : Int → Int) (h0 : 0 ≤ t)
    (ht : t < sa.toNat) : TU fr ua Lf Lu ff 13 sz sa t o r fl g := by
  unfold TU; refine goU 13 rfl rfl rfl ?_
  by_cases ht0 : t = 0
  · subst ht0; vrunV FatU_subst
    exact jU (u14 fr ua Lf Lu ff _ _ _ _ _ _ _) rfl rfl
  · vrunV FatU_subst
    exact jU (u14 fr ua Lf Lu ff _ _ _ _ _ _ _) rfl rfl

/-- Block 11 (while.end): the second room check; NULL (12) or the tail (13). -/
theorem u11 (sz sa : BitVec 64) (hsz : sa.toNat ≤ Lu) (t o r : Int) (fl : Bool) (g : Int → Int) (h0 : 0 ≤ t)
    (ht : t ≤ sa.toNat) : TU fr ua Lf Lu ff 11 sz sa t o r fl g := by
  unfold TU; refine goU 11 rfl rfl rfl ?_; vrunV FatU_subst
  refine ite_cases rfl rfl (fun _ => ?_) (fun hc => ?_)
  · exact jU (u12 fr ua Lf Lu ff _ _ _ _ _ _ g) rfl rfl
  · exact jU (u13 fr ua Lf Lu ff _ _ hsz _ _ _ _ g h0 (room_lt h0 ht hc)) rfl rfl

/-- Block 8 (if.end), the join of the six paths: the first room check; NULL (9), or the copy (10) and back to block 1 at
  (t + 1, o + 1), which is the premise H1 (the loop's induction hypothesis, given t < D). -/
theorem u8 (sz sa : BitVec 64) (hsz : sa.toNat ≤ Lu) (t o r : Int) (fl : Bool) (g : Int → Int) (h0 : 0 ≤ t)
    (ht : t ≤ sa.toNat) (ho : 0 ≤ o) (hoL : o < Lf)
    (H1 : t < sa.toNat → ∀ g' : Int → Int, TU fr ua Lf Lu ff 1 sz sa (t + 1) (o + 1) r fl g') :
    TU fr ua Lf Lu ff 8 sz sa t o r fl g := by
  unfold TU; refine goU 8 rfl rfl rfl ?_; vrunV FatU_subst
  refine ite_cases rfl rfl (fun _ => ?_) (fun hc => ?_)
  · exact jU (u9 fr ua Lf Lu ff _ _ _ _ _ _ g) rfl rfl
  · have htl : t < sa.toNat := room_lt h0 ht hc
    clear hsz; refine goU 10 rfl rfl rfl ?_; vrunV FatU_subst
    exact jU (H1 htl _) rfl rfl

/-- Block 7 (if.then): `from++` past the backslash (its probe reads from[o]), then block 8 at o + 1. -/
theorem u7 (sz sa : BitVec 64) (t o r : Int) (fl : Bool) (g : Int → Int) (ho : 0 ≤ o) (hoL : o < Lf)
    (H : TU fr ua Lf Lu ff 8 sz sa t (o + 1) r fl g) : TU fr ua Lf Lu ff 7 sz sa t o r fl g := by
  unfold TU; refine goU 7 rfl rfl rfl ?_; vrunV FatU_subst
  exact jU H rfl rfl

/-- SU3: the loop at block 1 by strong induction on k0 − o, k0 hnul's witness: 0 ≤ o, no zero in from[0, o), 0 ≤ t ≤ D. -/
theorem u1 (sz sa : BitVec 64) (hsz : sa.toNat ≤ Lu) (k0 : Int) (hk0 : 0 ≤ k0) (hkL : k0 < (Lf : Int))
    (hkz : BitVec.ofInt 8 (ff (fr + k0)) = 0) (r : Int) (fl : Bool) :
    ∀ (m : Nat) (t o : Int) (g : Int → Int), m = (k0 - o).toNat → 0 ≤ o → NoZ fr ff o → 0 ≤ t → t ≤ sa.toNat →
      TU fr ua Lf Lu ff 1 sz sa t o r fl g := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro t o g hm ho hz ht0 htD
    have hoL : o < Lf := noz_lt ⟨k0, hk0, hkL, hkz⟩ hz
    unfold TU; refine goU 1 rfl rfl rfl ?_; vrunV FatU_subst
    refine ite_cases rfl rfl (fun hc => ?_) (fun _ => ?_)
    · have hb : BitVec.ofInt 8 (ff (fr + o)) ≠ 0 := not_dec_true hc
      have hok : o < k0 := by
        by_cases h : o < k0
        · exact h
        · exfalso
          by_cases h' : o = k0
          · subst h'; exact hb hkz
          · exact hz k0 hk0 (by omega) hkz
      have hz1 := noz_succ hz hb
      have hoL1 : o + 1 < Lf := by omega
      -- every arrival at block 8 with from at o
      have H8o : ∀ g', TU fr ua Lf Lu ff 8 sz sa t o r fl g' := fun g' =>
        u8 fr ua Lf Lu ff sz sa hsz t o r fl g' ht0 htD ho hoL
          (fun htl g'' => ih _ (by omega) (t + 1) (o + 1) g'' rfl (by omega) hz1 (by omega) (by omega))
      refine goU 2 rfl rfl rfl ?_; vrunV FatU_subst
      refine ite_cases rfl rfl (fun _ => ?_) (fun _ => ?_)
      · refine goU 3 rfl rfl rfl ?_; vrunV FatU_subst
        refine ite_cases rfl rfl (fun hc1 => ?_) (fun _ => ?_)
        · have hb1 : BitVec.ofInt 8 (ff (fr + (o + 1))) ≠ 0 := sext8_ne (not_dec_true hc1)
          have hok1 : o + 1 < k0 := by
            by_cases h' : o + 1 = k0
            · exfalso; rw [← h'] at hkz; exact hb1 hkz
            · omega
          have hz2 := noz_succ hz1 hb1
          -- the skip: block 7, then block 8 with from at o + 1
          have H7 : TU fr ua Lf Lu ff 7 sz sa t o r fl g := u7 fr ua Lf Lu ff sz sa t o r fl g ho hoL
            (u8 fr ua Lf Lu ff sz sa hsz t (o + 1) r fl g ht0 htD (by omega) hoL1
              (fun htl g'' => ih _ (by omega) (t + 1) (o + 1 + 1) g'' rfl (by omega) hz2 (by omega) (by omega)))
          refine goU 4 rfl rfl rfl ?_; vrunV FatU_subst
          refine ite_cases rfl rfl (fun _ => ?_) (fun _ => ?_)
          · exact jU (H8o g) rfl rfl
          · refine goU 5 rfl rfl rfl ?_; vrunV FatU_subst
            refine ite_cases rfl rfl (fun _ => ?_) (fun _ => ?_)
            · refine goU 6 rfl rfl rfl ?_; vrunV FatU_subst
              refine ite_cases rfl rfl (fun _ => ?_) (fun _ => ?_)
              · exact jU (H8o g) rfl rfl
              · exact jU H7 rfl rfl
            · exact jU H7 rfl rfl
        · exact jU (H8o g) rfl rfl
      · exact jU (H8o g) rfl rfl
    · exact jU (u11 fr ua Lf Lu ff sz sa hsz t o r fl g ht0 htD) rfl rfl

/-- Block 0: size.addr := size, to := user_args (offset 0), from.addr := from (offset 0), then the loop. -/
theorem u0 (sa : BitVec 64) (size : Int) (hsz : (BitVec.ofInt 64 size).toNat ≤ Lu)
    (hnul : ∃ k : Int, 0 ≤ k ∧ k < (Lf : Int) ∧ BitVec.ofInt 8 (ff (fr + k)) = 0)
    (t o r : Int) (fl : Bool) (g : Int → Int) : TU fr ua Lf Lu ff 0 (BitVec.ofInt 64 size) sa t o r fl g := by
  obtain ⟨k0, hk0, hkL, hkz⟩ := hnul
  unfold TU; refine goU 0 rfl rfl rfl ?_; vrunV FatU_subst
  exact jU (u1 fr ua Lf Lu ff (BitVec.ofInt 64 size) (BitVec.ofInt 64 size) hsz k0 hk0 hkL hkz 0 false _ 0 0 g rfl
    (Int.le_refl 0) (noz_zero fr ff) (Int.le_refl 0) (by omega)) rfl rfl

end

/-- The lifted program: T's term for `unescape_one(user_args, size, from)` (fixed), user_args's capability at ua, from's at fr. -/
def eUnescFixed (ua size fr : Int) : Tm₂ := raiseT (tl_unesc_fixed_mc ua size fr)

/-- The entry with the dispatcher's fix atom FOLDED as `FatU`. -/
theorem eUnescFixed_eq (ua size fr : Int) : eUnescFixed ua size fr =
    .letOp (.m (.ofInt .w64)) [(.const (.int size))] tunit (.app FatU (.pair (.const (.int 0)) (.pair (.var 0)
      (.pair (.const (.bits .w64 (BitVec.ofNat Width.w64.n 0))) (.pair (.const (.int 0)) (.pair (.const (.int 0))
        (.pair (.const (.int 0)) (.pair (.const (.cap ua)) (.pair (.const (.cap fr)) (.pair (.const (.bool false))
          (.const (.int 0)))))))))))) := rfl

/-- SU1: the FIXED narrowed unescape loop is memory-safe at L2 over T's `--movechk` term. From from's region (holding a zero byte
  in the term's own reading) and user_args's (at least size's size_t reading of cells), no run faults, every stored pointer stays
  in its region (one past the end included), and every finishing run leaves from unchanged and user_args holding something.
  No sizing equation: size need not be strlen(from) + 1. -/
theorem unesc_fixed_safe (ua fr size : Int) (Lu Lf : Nat) (fu ff : Int → Int)
    (hsz : (BitVec.ofInt 64 size).toNat ≤ Lu)
    (hnul : ∃ k : Int, 0 ≤ k ∧ k < (Lf : Int) ∧ BitVec.ofInt 8 (ff (fr + k)) = 0) :
    Triple (RegionAt fr Lf ff ∗ RegionAt ua Lu fu) (eUnescFixed ua size fr) (PostU fr ua Lf Lu ff) := by
  rw [eUnescFixed_eq]
  vrunV FatU_subst
  exact jU (u0 fr ua Lf Lu ff _ size hsz hnul _ _ _ _ fu) rfl rfl

end Brownfield.SU

#print axioms Brownfield.SU.u1
#print axioms Brownfield.SU.unesc_fixed_safe
