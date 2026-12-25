/-
  STATUS-vir row 588 stage 3, a MEASUREMENT before the pin (not a proof of record): what one WHOLE walk of each DO16 block (18, 24)
  costs in `SrcInRange`'s stepper (SrcRN's vrunRSN), in SrcUv's one-block-per-declaration shape, so the cut (crc32's s4/s4b) is
  pinned from a reading. Each walk appears twice under `#count_heartbeats in`: as written (elaboration and kernel), and under
  `debug.skipKernelTC` (elaboration alone, what maxHeartbeats bounds). `#count_heartbeats` runs its command at maxHeartbeats 0, so
  a walk over the limit is COUNTED here, not failed. ⛔ The skipKernelTC copies are unsound by design; nothing here is of record.
-/
import Brownfield.S2B.SrcRN
import Brownfield.GreenAdlerCv
import Mathlib.Util.CountHeartbeats

set_option Elab.async false

namespace Brownfield.SRCA.Probe
open VIRC VIRL1 VIRL2 Brownfield Brownfield.SR Brownfield.SRS Brownfield.SRN Brownfield.AV
open Brownfield.MC (sA adRet)

/-- Block n's entry is in range from there on, on every store with region map R (SrcUv's SRUv, adler's state sA). -/
def SRAv (R : Finmap (fun _ : Int => Nat)) (b : Int) (k : Nat) (a l rv ad la s2 : BitVec 64) (n : BitVec 32) (o : Int) : Prop :=
  ∀ σ : Store, σ.R = R → SrcInRange (.app FatAv (sA k a l rv ad la s2 n o b), σ)

theorem goR {σ : Store} {a v : Atom₂} {c : Code} (k : Nat) (ha : Atom.eval a = some v)
    (hv : Atom.eval (.fst (Atom.subst v 0 FatAv)) = some (.const (.int k)))
    (hb : (splitN 64 tl_adler_cv_body).1[k]? = some c)
    (h : SrcInRange (((raiseT c).subst 0 v).subst 0 FatAv, σ))
    (hI : Atom.InR₂ (Atom.subst v 0 FatAv) := by hinr [Brownfield.MC.sA, Brownfield.MC.bv])
    (hA : Atom.InR₂ a := by hinr [Brownfield.MC.sA, Brownfield.MC.bv]) : SrcInRange (.app FatAv a, σ) :=
  enterR k av_chain ha hv hb hI hA h

theorem jR {σ : Store} {a a' v : Atom₂} (h : SrcInRange (.app FatAv a', σ)) (ha : Atom.eval a = some v)
    (ha' : Atom.eval a' = some v) (hA : Atom.InR₂ a := by hinr [Brownfield.MC.sA, Brownfield.MC.bv]) :
    SrcInRange (.app FatAv a, σ) :=
  jumpR h ha ha' hA

section
variable (R : Finmap (fun _ : Int => Nat)) (b : Int) (Lb : Nat) (hb : R.lookup b = some Lb) (hLb : Lb ≤ 2 ^ 60)
  (a l : BitVec 64)
include hb hLb

#count_heartbeats in
/-- Block 18 (do.body), WHOLE: 16 loads at o … o+15 and `buf += 16`, into block 19. -/
theorem p18 (rv ad la s2 : BitVec 64) (n : BitVec 32) (o : Int) (h0 : 0 ≤ o) (hoL : o ≤ Lb)
    (H19 : ∀ ad' s2' : BitVec 64, o + 15 < Lb → SRAv R b 19 a l rv ad' la s2' n (o + 16)) :
    SRAv R b 18 a l rv ad la s2 n o := by
  intro σ hσ
  refine goR 18 rfl rfl rfl ?_; vrunRSN FatAv_subst
  exact jR (H19 _ _ (by omega) _ (by assumption)) rfl rfl

#count_heartbeats in
set_option debug.skipKernelTC true in
theorem p18e (rv ad la s2 : BitVec 64) (n : BitVec 32) (o : Int) (h0 : 0 ≤ o) (hoL : o ≤ Lb)
    (H19 : ∀ ad' s2' : BitVec 64, o + 15 < Lb → SRAv R b 19 a l rv ad' la s2' n (o + 16)) :
    SRAv R b 18 a l rv ad la s2 n o := by
  intro σ hσ
  refine goR 18 rfl rfl rfl ?_; vrunRSN FatAv_subst
  exact jR (H19 _ _ (by omega) _ (by assumption)) rfl rfl

#count_heartbeats in
/-- Block 24 (while.body109), WHOLE: len − 16, 16 loads at o … o+15 and `buf += 16`, into block 23. -/
theorem p24 (rv ad la s2 : BitVec 64) (n : BitVec 32) (o : Int) (h0 : 0 ≤ o) (hoL : o ≤ Lb)
    (H23 : ∀ ad' la' s2' : BitVec 64, o + 15 < Lb → SRAv R b 23 a l rv ad' la' s2' n (o + 16)) :
    SRAv R b 24 a l rv ad la s2 n o := by
  intro σ hσ
  refine goR 24 rfl rfl rfl ?_; vrunRSN FatAv_subst
  exact jR (H23 _ _ _ (by omega) _ (by assumption)) rfl rfl

#count_heartbeats in
set_option debug.skipKernelTC true in
theorem p24e (rv ad la s2 : BitVec 64) (n : BitVec 32) (o : Int) (h0 : 0 ≤ o) (hoL : o ≤ Lb)
    (H23 : ∀ ad' la' s2' : BitVec 64, o + 15 < Lb → SRAv R b 23 a l rv ad' la' s2' n (o + 16)) :
    SRAv R b 24 a l rv ad la s2 n o := by
  intro σ hσ
  refine goR 24 rfl rfl rfl ?_; vrunRSN FatAv_subst
  exact jR (H23 _ _ _ (by omega) _ (by assumption)) rfl rfl

end

end Brownfield.SRCA.Probe
