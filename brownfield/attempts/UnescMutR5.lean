/-
  STATUS-vir row 543 stage 2 (PREDICTIONS-SUDO-TRIPLE-2): m2, sudo's FIXED unescape loop with its two room checks removed, is
  memory-safe at L2 over T's UNMODIFIED --movechk term (TL_unesc_m2_mc.lean, generated) under the CALLER's sizing alone: from has a
  zero byte at some k with k + 1 ≤ Lu (so its least zero L has L + 1 ≤ Lu, which sudo's sizing loop gives). m2 never reads size.
  With stage 1 this is SI6's term half: the room checks are needed only when the caller's sizing is dropped (stage 3's W3).
-/
import Brownfield.GreenUnesc1
import Brownfield.TL_unesc_m2_mc

namespace Brownfield.SM
open VIRC VIRL1 VIRL2
open Brownfield.SL (NoZ noz_zero noz_succ noz_lt sext8_ne not_dec_true post_ex)
open Brownfield.SU (PostU bv)

def DlM : Tm₂ := raiseT tl_unesc_m2_mc_body
def FatM : Atom₂ := .fix tunit tunit DlM

/-- T's dispatcher for m2 is a `chain` of 9 tested blocks and a default (kernel-checked, every tag). -/
theorem sm_chain : tl_unesc_m2_mc_body =
    chain 0 (splitN 64 tl_unesc_m2_mc_body).1 (splitN 64 tl_unesc_m2_mc_body).2 := rfl
example : (splitN 64 tl_unesc_m2_mc_body).1.length = 9 := rfl

/-- Block 9, `while.end`, is the chain's default: `*to++ = ' '`, `*--to = '\0'`, then `ret` user_args (taken mechanically
  from the generated term). -/
def mRet : Code := (.ite (.prim .eq [(.prim .add [(.fst (.snd (.snd (.snd (.var 0))))), (.const (.int 1))]), (.const (.int 0))]) (.letOp .store [(.fst (.snd (.snd (.snd (.snd (.snd (.var 0))))))), (.fst (.snd (.snd (.snd (.var 0))))), (.const (.int 32))] (.ite (.prim .eq [(.prim .add [(.prim .add [(.fst (.snd (.snd (.snd (.var 1))))), (.const (.int 1))]), (.const (.int (-1)))]), (.const (.int 0))]) (.letOp .store [(.fst (.snd (.snd (.snd (.snd (.snd (.var 1))))))), (.prim .add [(.prim .add [(.fst (.snd (.snd (.snd (.var 1))))), (.const (.int 1))]), (.const (.int (-1)))]), (.const (.int 0))] (.ret (.pair (.const (.bool true)) (.const (.int 0))))) (.letOp .load [(.fst (.snd (.snd (.snd (.snd (.snd (.var 1))))))), (.prim .sub [(.prim .add [(.prim .add [(.fst (.snd (.snd (.snd (.var 1))))), (.const (.int 1))]), (.const (.int (-1)))]), (.const (.int 1))])] (.letOp .store [(.fst (.snd (.snd (.snd (.snd (.snd (.var 2))))))), (.prim .add [(.prim .add [(.fst (.snd (.snd (.snd (.var 2))))), (.const (.int 1))]), (.const (.int (-1)))]), (.const (.int 0))] (.ret (.pair (.const (.bool true)) (.const (.int 0)))))))) (.letOp .load [(.fst (.snd (.snd (.snd (.snd (.snd (.var 0))))))), (.prim .sub [(.prim .add [(.fst (.snd (.snd (.snd (.var 0))))), (.const (.int 1))]), (.const (.int 1))])] (.letOp .store [(.fst (.snd (.snd (.snd (.snd (.snd (.var 1))))))), (.fst (.snd (.snd (.snd (.var 1))))), (.const (.int 32))] (.ite (.prim .eq [(.prim .add [(.prim .add [(.fst (.snd (.snd (.snd (.var 2))))), (.const (.int 1))]), (.const (.int (-1)))]), (.const (.int 0))]) (.letOp .store [(.fst (.snd (.snd (.snd (.snd (.snd (.var 2))))))), (.prim .add [(.prim .add [(.fst (.snd (.snd (.snd (.var 2))))), (.const (.int 1))]), (.const (.int (-1)))]), (.const (.int 0))] (.ret (.pair (.const (.bool true)) (.const (.int 0))))) (.letOp .load [(.fst (.snd (.snd (.snd (.snd (.snd (.var 2))))))), (.prim .sub [(.prim .add [(.prim .add [(.fst (.snd (.snd (.snd (.var 2))))), (.const (.int 1))]), (.const (.int (-1)))]), (.const (.int 1))])] (.letOp .store [(.fst (.snd (.snd (.snd (.snd (.snd (.var 3))))))), (.prim .add [(.prim .add [(.fst (.snd (.snd (.snd (.var 3))))), (.const (.int 1))]), (.const (.int (-1)))]), (.const (.int 0))] (.ret (.pair (.const (.bool true)) (.const (.int 0))))))))))
theorem sm_default : (splitN 64 tl_unesc_m2_mc_body).2 = mRet := rfl

theorem FatM_subst (k : Nat) (v : Atom₂) : Atom.subst FatM k v = FatM :=
  Atom.subst_wfB FatM v (n := 0) rfl (Nat.zero_le k)

/-- T's state: the tag, then [size, size.addr] as `bits 64`, the offsets of to and from.addr, user_args's and from's caps. -/
def sM (k : Nat) (sz sa : BitVec 64) (t o u f : Int) : Atom₂ :=
  .pair (.const (.int k)) (.pair (bv sz) (.pair (bv sa) (.pair (.const (.int t)) (.pair (.const (.int o))
    (.pair (.const (.cap u)) (.pair (.const (.cap f)) (.const (.int 0))))))))

def TM (fr ua : Int) (Lf Lu : Nat) (ff : Int → Int) (k : Nat) (sz sa : BitVec 64) (t o : Int) (g : Int → Int) : Prop :=
  Triple (RegionAt fr Lf ff ∗ RegionAt ua Lu g) (.app FatM (sM k sz sa t o ua fr)) (PostU fr ua Lf Lu ff)

theorem goM {P : Assn} {Q : Atom₂ → Assn} {a v : Atom₂} {c : Code} (t : Nat) (ha : Atom.eval a = some v)
    (hv : Atom.eval (.fst (Atom.subst v 0 FatM)) = some (.const (.int t)))
    (hb : (splitN 64 tl_unesc_m2_mc_body).1[t]? = some c)
    (h : Triple P (((raiseT c).subst 0 v).subst 0 FatM) Q) : Triple P (.app FatM a) Q :=
  enter t sm_chain ha hv hb h

theorem goRM {P : Assn} {Q : Atom₂ → Assn} {a v : Atom₂} (ha : Atom.eval a = some v)
    (hv : Atom.eval (.fst (Atom.subst v 0 FatM)) = some (.const (.int 9)))
    (h : Triple P (((raiseT mRet).subst 0 v).subst 0 FatM) Q) : Triple P (.app FatM a) Q := by
  rw [← sm_default] at h
  exact enter_default 9 sm_chain ha hv rfl h

theorem jM {P : Assn} {Q : Atom₂ → Assn} {a a' v : Atom₂} (h : Triple P (.app FatM a') Q)
    (ha : Atom.eval a = some v) (ha' : Atom.eval a' = some v) : Triple P (.app FatM a) Q :=
  jump_congr h ha ha'

section
variable (fr ua : Int) (Lf Lu : Nat) (ff : Int → Int)

/-- Block 9: the trailing `' '` at t < Lu (to's probe reads user_args[t]), `*--to = '\0'` at t (probe at t − 1 only when t ≠ 0),
  then the `ret`. No room check: t < Lu comes from the caller's sizing. -/
theorem w9 (sz sa : BitVec 64) (t o : Int) (g : Int → Int) (h0 : 0 ≤ t) (ht : t < Lu) : TM fr ua Lf Lu ff 9 sz sa t o g := by
  unfold TM; refine goRM rfl rfl ?_; unfold mRet
  by_cases ht0 : t = 0
  · subst ht0; vrunV FatM_subst; exact ret_rule' rfl (fun _ h => post_ex h)
  · vrunV FatM_subst; exact ret_rule' rfl (fun _ h => post_ex h)

/-- Block 8 (if.end): the copy `*to++ = *from++` at (t, o), then block 1 at (t + 1, o + 1), the premise H1. -/
theorem w8 (sz sa : BitVec 64) (t o : Int) (g : Int → Int) (h0 : 0 ≤ t) (ht : t < Lu) (ho : 0 ≤ o) (hoL : o < Lf)
    (H1 : ∀ g' : Int → Int, TM fr ua Lf Lu ff 1 sz sa (t + 1) (o + 1) g') : TM fr ua Lf Lu ff 8 sz sa t o g := by
  unfold TM; refine goM 8 rfl rfl rfl ?_; vrunV FatM_subst
  exact jM (H1 _) rfl rfl

/-- Block 7 (if.then): `from++` past the backslash, then block 8 at o + 1. -/
theorem w7 (sz sa : BitVec 64) (t o : Int) (g : Int → Int) (ho : 0 ≤ o) (hoL : o < Lf)
    (H : TM fr ua Lf Lu ff 8 sz sa t (o + 1) g) : TM fr ua Lf Lu ff 7 sz sa t o g := by
  unfold TM; refine goM 7 rfl rfl rfl ?_; vrunV FatM_subst
  exact jM H rfl rfl

/-- SM3: the loop at block 1 by strong induction on k0 − o: 0 ≤ o, no zero in from[0, o), 0 ≤ t ≤ o. -/
theorem w1 (sz sa : BitVec 64) (k0 : Int) (hk0 : 0 ≤ k0) (hkL : k0 < (Lf : Int))
    (hkz : BitVec.ofInt 8 (ff (fr + k0)) = 0) (hkU : k0 + 1 ≤ (Lu : Int)) :
    ∀ (m : Nat) (t o : Int) (g : Int → Int), m = (k0 - o).toNat → 0 ≤ o → NoZ fr ff o → 0 ≤ t → t ≤ o →
      TM fr ua Lf Lu ff 1 sz sa t o g := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro t o g hm ho hz ht0 hto; clear hto
    have hoL : o < Lf := noz_lt ⟨k0, hk0, hkL, hkz⟩ hz
    have hok0 : o ≤ k0 := by
      by_cases h : o ≤ k0
      · exact h
      · exact absurd hkz (hz k0 hk0 (by omega))
    unfold TM; refine goM 1 rfl rfl rfl ?_; vrunV FatM_subst
    refine ite_cases rfl rfl (fun hc => ?_) (fun _ => ?_)
    · have hb : BitVec.ofInt 8 (ff (fr + o)) ≠ 0 := not_dec_true hc
      have hok : o < k0 := by
        by_cases h' : o = k0
        · subst h'; exact absurd hkz hb
        · omega
      have hz1 := noz_succ hz hb
      have hoL1 : o + 1 < Lf := by omega
      have H8o : ∀ g', TM fr ua Lf Lu ff 8 sz sa t o g' := fun g' =>
        w8 fr ua Lf Lu ff sz sa t o g' ht0 (by omega) ho hoL
          (fun g'' => ih _ (by omega) (t + 1) (o + 1) g'' rfl (by omega) hz1 (by omega) (by omega))
      refine goM 2 rfl rfl rfl ?_; vrunV FatM_subst
      refine ite_cases rfl rfl (fun _ => ?_) (fun _ => ?_)
      · refine goM 3 rfl rfl rfl ?_; vrunV FatM_subst
        refine ite_cases rfl rfl (fun hc1 => ?_) (fun _ => ?_)
        · have hb1 : BitVec.ofInt 8 (ff (fr + (o + 1))) ≠ 0 := sext8_ne (not_dec_true hc1)
          have hok1 : o + 1 < k0 := by
            by_cases h' : o + 1 = k0
            · exfalso; rw [← h'] at hkz; exact hb1 hkz
            · omega
          have hz2 := noz_succ hz1 hb1
          have H7 : TM fr ua Lf Lu ff 7 sz sa t o g := w7 fr ua Lf Lu ff sz sa t o g ho hoL
            (w8 fr ua Lf Lu ff sz sa t (o + 1) g ht0 (by omega) (by omega) hoL1
              (fun g'' => ih _ (by omega) (t + 1) (o + 1 + 1) g'' rfl (by omega) hz2 (by omega) (by omega)))
          refine goM 4 rfl rfl rfl ?_; vrunV FatM_subst
          refine ite_cases rfl rfl (fun _ => ?_) (fun _ => ?_)
          · exact jM (H8o g) rfl rfl
          · refine goM 5 rfl rfl rfl ?_; vrunV FatM_subst
            refine ite_cases rfl rfl (fun _ => ?_) (fun _ => ?_)
            · refine goM 6 rfl rfl rfl ?_; vrunV FatM_subst
              refine ite_cases rfl rfl (fun _ => ?_) (fun _ => ?_)
              · exact jM (H8o g) rfl rfl
              · exact jM H7 rfl rfl
            · exact jM H7 rfl rfl
        · exact jM (H8o g) rfl rfl
      · exact jM (H8o g) rfl rfl
    · exact jM (w9 fr ua Lf Lu ff sz sa t o g ht0 (by omega)) rfl rfl

/-- Block 0: size.addr := size, to := user_args (offset 0), from.addr := from (offset 0), then the loop. -/
theorem w0 (sz sa : BitVec 64) (hzc : ∃ k : Int, 0 ≤ k ∧ k < (Lf : Int) ∧ BitVec.ofInt 8 (ff (fr + k)) = 0 ∧ k + 1 ≤ (Lu : Int))
    (t o : Int) (g : Int → Int) : TM fr ua Lf Lu ff 0 sz sa t o g := by
  obtain ⟨k0, hk0, hkL, hkz, hkU⟩ := hzc
  unfold TM; refine goM 0 rfl rfl rfl ?_; vrunV FatM_subst
  exact jM (w1 fr ua Lf Lu ff sz sz k0 hk0 hkL hkz hkU _ 0 0 g rfl (Int.le_refl 0) (noz_zero fr ff) (Int.le_refl 0)
    (Int.le_refl 0)) rfl rfl

end

/-- The lifted program: T's term for m2's `unescape_one(user_args, size, from)`. -/
def eUnescM2 (ua size fr : Int) : Tm₂ := raiseT (tl_unesc_m2_mc ua size fr)

/-- The entry with the dispatcher's fix atom FOLDED as `FatM` (taken mechanically from the generated term). -/
theorem eUnescM2_eq (ua size fr : Int) : eUnescM2 ua size fr =
    .letOp (.m (.ofInt .w64)) [(.const (.int size))] tunit (.app FatM (.pair (.const (.int 0)) (.pair (.var 0) (.pair (.const (.bits .w64 (BitVec.ofNat Width.w64.n 0))) (.pair (.const (.int 0)) (.pair (.const (.int 0)) (.pair (.const (.cap ua)) (.pair (.const (.cap fr)) (.const (.int 0)))))))))) := rfl

/-- SM1: m2 (the fix with its room checks removed) is memory-safe at L2 over T's `--movechk` term under the caller's sizing alone:
  from has a zero byte at some k with k + 1 ≤ Lu. No hypothesis on size, which m2 never reads. -/
theorem unesc_m2_safe (ua fr size : Int) (Lu Lf : Nat) (fu ff : Int → Int)
    (hzc : ∃ k : Int, 0 ≤ k ∧ k < (Lf : Int) ∧ BitVec.ofInt 8 (ff (fr + k)) = 0 ∧ k + 1 ≤ (Lu : Int)) :
    Triple (RegionAt fr Lf ff ∗ RegionAt ua Lu fu) (eUnescM2 ua size fr) (PostU fr ua Lf Lu ff) := by
  rw [eUnescM2_eq]
  vrunV FatM_subst
  exact jM (w0 fr ua Lf Lu ff _ _ hzc _ _ fu) rfl rfl

end Brownfield.SM

#print axioms Brownfield.SM.w1
#print axioms Brownfield.SM.unesc_m2_safe
