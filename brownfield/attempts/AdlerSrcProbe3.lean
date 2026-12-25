/-
  STATUS-vir row 588 stage 3, a THIRD measurement before the pin (not a proof of record; it ends each walk in `sorry` on purpose).
  bf-293 read a whole walk of block 18 at 392,541 heartbeats of elaboration; bf-294 read it at 528,293 with every bits `.m`
  erased, so the growing data value is NOT the cost. The model under test: a step costs in proportion to the block text still
  ahead of it (each step's substitution and `vnorm` pass), so a prefix of k bindings costs about Σ_{i<k} (96 − i) of the whole's
  Σ_{i<96} (96 − i) = 4,656: 34 % at k = 18, 59 % at k = 36, 75 % at k = 48. If that holds, a cut does not rescue the prefix,
  which still carries the suffix's text; the cut points must be chosen by it. Each prefix is walked by crc32's s4 form
  (`iterate k (vstepRSN; (try vnorm …))`) under `debug.skipKernelTC` (elaboration alone). ⛔ Unsound by design; not of record.
-/
import Brownfield.S2B.SrcRN
import Brownfield.GreenAdlerCv
import Mathlib.Util.CountHeartbeats

set_option Elab.async false

namespace Brownfield.SRCA.Probe3
open VIRC VIRL1 VIRL2 Brownfield Brownfield.SR Brownfield.SRS Brownfield.SRN Brownfield.AV
open Brownfield.MC (sA adRet)

def SRAv (R : Finmap (fun _ : Int => Nat)) (b : Int) (k : Nat) (a l rv ad la s2 : BitVec 64) (n : BitVec 32) (o : Int) : Prop :=
  ∀ σ : Store, σ.R = R → SrcInRange (.app FatAv (sA k a l rv ad la s2 n o b), σ)

theorem goR {σ : Store} {a v : Atom₂} {c : Code} (k : Nat) (ha : Atom.eval a = some v)
    (hv : Atom.eval (.fst (Atom.subst v 0 FatAv)) = some (.const (.int k)))
    (hb : (splitN 64 tl_adler_cv_body).1[k]? = some c)
    (h : SrcInRange (((raiseT c).subst 0 v).subst 0 FatAv, σ))
    (hI : Atom.InR₂ (Atom.subst v 0 FatAv) := by hinr [Brownfield.MC.sA, Brownfield.MC.bv])
    (hA : Atom.InR₂ a := by hinr [Brownfield.MC.sA, Brownfield.MC.bv]) : SrcInRange (.app FatAv a, σ) :=
  enterR k av_chain ha hv hb hI hA h

section
variable (R : Finmap (fun _ : Int => Nat)) (b : Int) (Lb : Nat) (hb : R.lookup b = some Lb) (hLb : Lb ≤ 2 ^ 60)
  (a l : BitVec 64)
include hb hLb

#count_heartbeats in
set_option debug.skipKernelTC true in
theorem k18 (rv ad la s2 : BitVec 64) (n : BitVec 32) (o : Int) (h0 : 0 ≤ o) (hoL : o ≤ Lb) :
    SRAv R b 18 a l rv ad la s2 n o := by
  intro σ hσ
  refine goR 18 rfl rfl rfl ?_; (try vnorm FatAv_subst)
  iterate 18 (vstepRSN; (try vnorm FatAv_subst))
  sorry

#count_heartbeats in
set_option debug.skipKernelTC true in
theorem k36 (rv ad la s2 : BitVec 64) (n : BitVec 32) (o : Int) (h0 : 0 ≤ o) (hoL : o ≤ Lb) :
    SRAv R b 18 a l rv ad la s2 n o := by
  intro σ hσ
  refine goR 18 rfl rfl rfl ?_; (try vnorm FatAv_subst)
  iterate 36 (vstepRSN; (try vnorm FatAv_subst))
  sorry

#count_heartbeats in
set_option debug.skipKernelTC true in
theorem k48 (rv ad la s2 : BitVec 64) (n : BitVec 32) (o : Int) (h0 : 0 ≤ o) (hoL : o ≤ Lb) :
    SRAv R b 18 a l rv ad la s2 n o := by
  intro σ hσ
  refine goR 18 rfl rfl rfl ?_; (try vnorm FatAv_subst)
  iterate 48 (vstepRSN; (try vnorm FatAv_subst))
  sorry

end

end Brownfield.SRCA.Probe3
