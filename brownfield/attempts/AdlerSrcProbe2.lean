/-
  STATUS-vir row 588 stage 3, a SECOND measurement before the pin (not a proof of record). bf-293 (AdlerSrcProbe) read a whole walk
  of block 18 at 392,541 heartbeats of elaboration and block 24 at 395,378: about twice the limit. SrcR.lean's own note on
  `genOk` names the cause (bf-219/223): carrying the exact data value makes each step's term grow with the rounds. Its erasing
  rule `srcR_mopB` is guarded by a policy that excludes `.bin .add`, which is adler's whole data path (adler += byte; sum2 +=
  adler). The policy argument is not used by its proof. `srcR_mopA` here is srcR_mopB without the policy, and `vstepRSA` is SrcRN's
  vstepRSN with that erasure tried first on every `.m` whose result is bits. Same two walks, same counts, as bf-293.
  ⛔ The skipKernelTC copies are unsound by design; nothing here is of record.
-/
import Brownfield.S2B.SrcRN
import Brownfield.GreenAdlerCv
import Mathlib.Util.CountHeartbeats

set_option Elab.async false

namespace Brownfield.SRCA.Probe2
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

theorem jR {σ : Store} {a a' v : Atom₂} (h : SrcInRange (.app FatAv a', σ)) (ha : Atom.eval a = some v)
    (ha' : Atom.eval a' = some v) (hA : Atom.InR₂ a := by hinr [Brownfield.MC.sA, Brownfield.MC.bv]) :
    SrcInRange (.app FatAv a, σ) :=
  jumpR h ha ha' hA

/-- srcR_mopB without its policy: a bits `.m` result is erased to ANY bits constant. -/
theorem srcR_mopA {q : MOp} {as : List Atom₂} {τ : Ty₂} {e : Tm₂} {σ : Store} {vs : List Atom₂} {w : Width}
    {x : BitVec w.n} (hvs : Atom.evalL as = some vs) (hq : (VIRL1.constsOf vs).bind q.apply = some (.bits w x))
    (hh : Atom.InRL₂ as) (h : ∀ y : BitVec w.n, SrcInRange (e.subst 0 (.const (.bits w y)), σ)) :
    SrcInRange (.letOp (.m q) as τ e, σ) :=
  srcR_mop hvs hq hh (h x)

/-- vstepRSN with the erasure first on every `.m` whose result is bits. -/
macro "vstepRSA" : tactic => `(tactic| first
  | refine srcR_mopA rfl rfl (inRL_of_noPrim rfl) (fun _ => ?_)
  | vstepRSN)

syntax "vrunRSA " ident : tactic
macro_rules
  | `(tactic| vrunRSA $h) => `(tactic| ((try vnorm $h); repeat (any_goals (vstepRSA; try vnorm $h))))

section
variable (R : Finmap (fun _ : Int => Nat)) (b : Int) (Lb : Nat) (hb : R.lookup b = some Lb) (hLb : Lb ≤ 2 ^ 60)
  (a l : BitVec 64)
include hb hLb

#count_heartbeats in
theorem q18 (rv ad la s2 : BitVec 64) (n : BitVec 32) (o : Int) (h0 : 0 ≤ o) (hoL : o ≤ Lb)
    (H19 : ∀ ad' s2' : BitVec 64, o + 15 < Lb → SRAv R b 19 a l rv ad' la s2' n (o + 16)) :
    SRAv R b 18 a l rv ad la s2 n o := by
  intro σ hσ
  refine goR 18 rfl rfl rfl ?_; vrunRSA FatAv_subst
  exact jR (H19 _ _ (by omega) _ (by assumption)) rfl rfl

#count_heartbeats in
set_option debug.skipKernelTC true in
theorem q18e (rv ad la s2 : BitVec 64) (n : BitVec 32) (o : Int) (h0 : 0 ≤ o) (hoL : o ≤ Lb)
    (H19 : ∀ ad' s2' : BitVec 64, o + 15 < Lb → SRAv R b 19 a l rv ad' la s2' n (o + 16)) :
    SRAv R b 18 a l rv ad la s2 n o := by
  intro σ hσ
  refine goR 18 rfl rfl rfl ?_; vrunRSA FatAv_subst
  exact jR (H19 _ _ (by omega) _ (by assumption)) rfl rfl

#count_heartbeats in
theorem q24 (rv ad la s2 : BitVec 64) (n : BitVec 32) (o : Int) (h0 : 0 ≤ o) (hoL : o ≤ Lb)
    (H23 : ∀ ad' la' s2' : BitVec 64, o + 15 < Lb → SRAv R b 23 a l rv ad' la' s2' n (o + 16)) :
    SRAv R b 24 a l rv ad la s2 n o := by
  intro σ hσ
  refine goR 24 rfl rfl rfl ?_; vrunRSA FatAv_subst
  exact jR (H23 _ _ _ (by omega) _ (by assumption)) rfl rfl

#count_heartbeats in
set_option debug.skipKernelTC true in
theorem q24e (rv ad la s2 : BitVec 64) (n : BitVec 32) (o : Int) (h0 : 0 ≤ o) (hoL : o ≤ Lb)
    (H23 : ∀ ad' la' s2' : BitVec 64, o + 15 < Lb → SRAv R b 23 a l rv ad' la' s2' n (o + 16)) :
    SRAv R b 24 a l rv ad la s2 n o := by
  intro σ hσ
  refine goR 24 rfl rfl rfl ?_; vrunRSA FatAv_subst
  exact jR (H23 _ _ _ (by omega) _ (by assumption)) rfl rfl

end

end Brownfield.SRCA.Probe2
