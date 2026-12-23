/-
  STATUS-vir row 827 stage S3b, the PROFILE of block 22 BEFORE the pin (PLAN-UNESC-W-X86-S3 §3: b22 reads WALKED 305,746, θ
  200,000, decl ≥ 2, and the planner decides a dispatch's tests where srcR_dispR splits them). A DRY attempts copy, a measurement
  only: the frame SRU (sWv's 12 slots, splitN 56, default 28) and block 22's lemma under `#count_heartbeats in`, Elab.async off
  (card count-heartbeats-async). The helm's condition rides with W: under --in-tag the caller's pointer array holds TAGS, not
  addresses, so the program is not byte-for-byte sudo's caller.
-/
import Brownfield.S2B.SrcDispR
import Brownfield.GreenUnescWJ
import Mathlib.Util.CountHeartbeats

set_option Elab.async false

namespace Brownfield.SRCUWP
open VIRC VIRL1 VIRL2 Brownfield Brownfield.SR Brownfield.SRS Brownfield.SRN

/-- Block k's entry is in range from there on, on every store with region map R. -/
def SRU (R : Finmap (fun _ : Int => Nat)) (NewArgv call s1 s2 : Int) (k : Nat) (s_size s_d7 : BitVec 64)
    (s_av s_to s_from s_retval : Int) (s_retval_nul : Bool) (s_from_tag : Int) : Prop :=
  ∀ σ : Store, σ.R = R → SrcInRange (.app WV.FatWv (WV.sWv k s_size s_d7 s_av s_to s_from s_retval NewArgv call s1 s2 s_retval_nul s_from_tag), σ)

theorem goRU {σ : Store} {a v : Atom₂} {c : Code} (k : Nat) (ha : Atom.eval a = some v)
    (hv : Atom.eval (.fst (Atom.subst v 0 WV.FatWv)) = some (.const (.int k)))
    (hb : (splitN 56 unesc_w_fixed_mcvj_body).1[k]? = some c)
    (h : SrcInRange (((raiseT c).subst 0 v).subst 0 WV.FatWv, σ))
    (hI : Atom.InR₂ (Atom.subst v 0 WV.FatWv) := by hinr [WV.sWv])
    (hA : Atom.InR₂ a := by hinr [WV.sWv]) : SrcInRange (.app WV.FatWv a, σ) :=
  enterR k WV.wv_chain ha hv hb hI hA h

theorem jRU {σ : Store} {a a' v : Atom₂} (h : SrcInRange (.app WV.FatWv a', σ)) (ha : Atom.eval a = some v)
    (ha' : Atom.eval a' = some v) (hA : Atom.InR₂ a := by first | exact inR_of_noPrim rfl | ((repeat' (first | exact inR_of_noPrim rfl | refine inR_pair ?_ ?_)); all_goals hinr [WV.sWv])) :
    SrcInRange (.app WV.FatWv a, σ) :=
  jumpR h ha ha' hA

section
variable (R : Finmap (fun _ : Int => Nat)) (NewArgv call s1 s2 : Int) (La Lc L1 L2 : Nat)
    (hNA : R.lookup NewArgv = some La) (hCL : R.lookup call = some Lc) (hS1 : R.lookup s1 = some L1) (hS2 : R.lookup s2 = some L2)
    (hLa : La ≤ 2 ^ 60) (hLc : Lc ≤ 2 ^ 60) (hL1 : L1 ≤ 2 ^ 60) (hL2 : L2 ≤ 2 ^ 60)
include hNA hCL hS1 hS2 hLa hLc hL1 hL2

/-- Block 22 (if.end39, `*to++ = *from++`): the guard on from + 1 decided (0 ≤ from), from's probe and from's read THROUGH THE
  DISPATCH (each gives from < L1 or from < L2), the poison join, the guard on to + 1 decided (0 ≤ to), call's probe at to (to < Lc),
  the store at call[to], then block 13 at to + 1, from + 1. -/
#count_heartbeats in
theorem w22R (s_size s_d7 : BitVec 64) (s_av s_to s_from s_retval : Int) (s_retval_nul : Bool) (s_from_tag : Int)
    (ht0 : 0 ≤ s_to) (htL : s_to ≤ Lc) (hf0 : 0 ≤ s_from) (hfL : s_from ≤ 2 ^ 60)
    (H13 : 0 ≤ s_to + 1 → s_to + 1 ≤ Lc → 0 ≤ s_from + 1 → s_from + 1 ≤ 2 ^ 60 →
      SRU R NewArgv call s1 s2 13 s_size s_d7 s_av (s_to + 1) (s_from + 1) s_retval s_retval_nul s_from_tag) :
    SRU R NewArgv call s1 s2 22 s_size s_d7 s_av s_to s_from s_retval s_retval_nul s_from_tag := by
  intro σ hσ
  have h60a : La ≤ 1152921504606846976 := hLa
  have h60c : Lc ≤ 1152921504606846976 := hLc
  have h601 : L1 ≤ 1152921504606846976 := hL1
  have h602 : L2 ≤ 1152921504606846976 := hL2
  refine goRU 22 rfl rfl rfl ?_; vrunRSNJGDR WV.FatWv_subst
  all_goals exact jRU (H13 (by omega) (by omega) (by omega) (by omega) _ (by assumption)) rfl rfl

end

end Brownfield.SRCUWP
