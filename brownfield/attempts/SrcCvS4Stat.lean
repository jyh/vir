/- A MEASUREMENT probe, never a proof (STATUS-vir row 574, the 128th head). bf-233's profile (attempts/SrcCvS4P3.lean, 3,000,000)
   showed s4's per-step `refine` growing from ~10 ms in block 4's first round to ~400 ms in its eighth, omega 31 → 195 ms, and one
   simp per round 0.68 → 8.8 s, while block 4's own code is eight rounds of 13 bindings that do not grow. Each example walks block 4
   ONE STEP AT A TIME and logs, after every step, what could be accumulating: heartbeats, the goal count, the locals, the target's
   allocated objects, and the mvar context's declarations and assignments. Each ends in `sorry`.
   A: vstepR as it stands. B: vstepR WITHOUT srcR_mopB (exact values; no fresh local per data op). C: vstepR, then every local
   that can be cleared (all but the five bound facts) is cleared after each step.
   bf-234 (this file's first build) did not elaborate `vstat`: its counters were inferred as MessageData; they are ascribed Nat. -/
import Brownfield.S2B.SrcR
import Brownfield.GreenCrc32Cv
import Mathlib.Tactic.ClearExcept

namespace Brownfield.SRCST
open VIRC VIRL1 VIRL2 Brownfield Brownfield.SR Brownfield.CVS
open Brownfield.CR (sC cRet)
open Lean Elab Tactic Meta in
/-- Log the state's measures; never changes a goal. -/
elab "vstat " s:str : tactic => withMainContext do
  let hb ← IO.getNumHeartbeats
  let gs ← getGoals
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let lctx := (← g.getDecl).lctx
  let mut nl : Nat := 0
  let mut lsz : Nat := 0
  for d in lctx do
    if !d.isImplementationDetail then
      nl := nl + 1
      lsz := lsz + (← (← instantiateMVars d.type).numObjs)
  let tsz : Nat ← t.numObjs
  let mctx ← getMCtx
  let ne : Nat := mctx.eAssignment.foldl (fun (n : Nat) _ _ => n + 1) 0
  let nd : Nat := mctx.dAssignment.foldl (fun (n : Nat) _ _ => n + 1) 0
  let nm : Nat := mctx.decls.foldl (fun (n : Nat) _ _ => n + 1) 0
  let msg : String := s!"VSTAT {s.getString} hb={hb / 1000} goals={gs.length} locals={nl} lctxobjs={lsz} tobjs={tsz} " ++
    s!"tdepth={t.approxDepth} mdecls={nm} eassign={ne} dassign={nd}"
  logInfo msg

def SRCv (_b _t : Int) (_B : Nat) (σ : Store) (k : Nat) (c l rv ca la : BitVec 64) (o : Int) : Prop :=
  SrcInRange (.app FatCv (sC k c l rv ca la o _b _t), σ)

theorem goR {σ : Store} {a v : Atom₂} {c : Code} (k : Nat) (ha : Atom.eval a = some v)
    (hv : Atom.eval (.fst (Atom.subst v 0 FatCv)) = some (.const (.int k)))
    (hb : (splitN 64 tl_crc32_cv_body).1[k]? = some c)
    (h : SrcInRange (((raiseT c).subst 0 v).subst 0 FatCv, σ))
    (hI : Atom.InR₂ (Atom.subst v 0 FatCv) := by hinr [Brownfield.CR.sC, Brownfield.CR.bv])
    (hA : Atom.InR₂ a := by hinr [Brownfield.CR.sC, Brownfield.CR.bv]) : SrcInRange (.app FatCv a, σ) :=
  enterR k cv_chain ha hv hb hI hA h

/-- B's stepper: vstepR's alternatives with srcR_mopB removed (every layer op carries its exact value). -/
macro "vstepRB" : tactic => `(tactic| first
  | refine srcR_letRet rfl (by hinr [Atom.InR₂]) ?_
  | refine srcR_mop rfl rfl (by hinr [Atom.InR₂]) ?_
  | (refine srcR_ite_true rfl ?_ (by hinr [Atom.InR₂]) ?_; (simp [S₂, Const.toBool, Const.ofL1, Cmp.ap, Width.n, BitVec.ult, BitVec.ule] <;> vomega))
  | (refine srcR_ite_false rfl ?_ (by hinr [Atom.InR₂]) ?_; (simp [S₂, Const.toBool, Const.ofL1, Cmp.ap, Width.n, BitVec.ult, BitVec.ule] <;> vomega))
  | refine srcR_ld rfl (by hinr [Atom.InR₂]) (fun _ => ?_)
  | fail "vstepRB: no in-block rule applies")

set_option maxHeartbeats 3000000 in
/-- A: vstepR as it stands. -/
example (b t : Int) (B : Nat) (σ : Store) (hB : B ≤ 2 ^ 60) (len : Int) (hL : len ≤ B) (c l rv ca la : BitVec 64) (o : Int)
    (h8 : 8 ≤ la.toNat) (ho : 0 ≤ o) (hinv : o + la.toNat = len) : SRCv b t B σ 4 c l rv ca la o := by
  unfold SRCv; refine goR 4 rfl rfl rfl ?_
  vstat "A entry"
  (try vnorm FatCv_subst)
  vstat "A norm"
  iterate 105 (vstepR; (try vnorm FatCv_subst); vstat "A s")
  vstat "A walked"
  sorry

set_option maxHeartbeats 3000000 in
/-- B: no srcR_mopB. -/
example (b t : Int) (B : Nat) (σ : Store) (hB : B ≤ 2 ^ 60) (len : Int) (hL : len ≤ B) (c l rv ca la : BitVec 64) (o : Int)
    (h8 : 8 ≤ la.toNat) (ho : 0 ≤ o) (hinv : o + la.toNat = len) : SRCv b t B σ 4 c l rv ca la o := by
  unfold SRCv; refine goR 4 rfl rfl rfl ?_
  vstat "B entry"
  (try vnorm FatCv_subst)
  vstat "B norm"
  iterate 105 (vstepRB; (try vnorm FatCv_subst); vstat "B s")
  vstat "B walked"
  sorry

set_option maxHeartbeats 3000000 in
/-- C: vstepR, then clear every local that can be cleared but the five bound facts. -/
example (b t : Int) (B : Nat) (σ : Store) (hB : B ≤ 2 ^ 60) (len : Int) (hL : len ≤ B) (c l rv ca la : BitVec 64) (o : Int)
    (h8 : 8 ≤ la.toNat) (ho : 0 ≤ o) (hinv : o + la.toNat = len) : SRCv b t B σ 4 c l rv ca la o := by
  unfold SRCv; refine goR 4 rfl rfl rfl ?_
  vstat "C entry"
  (try vnorm FatCv_subst)
  vstat "C norm"
  iterate 105 (vstepR; (try vnorm FatCv_subst); (try clear * - hB hL h8 ho hinv); vstat "C s")
  vstat "C walked"
  sorry

end Brownfield.SRCST
