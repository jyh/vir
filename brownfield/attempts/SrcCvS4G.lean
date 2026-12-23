/- bf-237 PROBE (row 574, the 128th head): bf-236's F walk left the eight buf loads quadratic (3.3k → 163k) with the chain lemmas present, and the jump's hA still fell to simp. G asks, inside the walk, whether inR_chain2 MATCHES at step 29 (a depth-2 chain) and at the jump (depth 8), and splits one buf load's cost into refine+hvs, the side goal, and vnorm. -/
/- A MEASUREMENT probe with a candidate proof (STATUS-vir row 574, the 128th head). bf-235 (attempts/SrcCvS4Stat.lean) measured
   block 4's walk per step, in maxHeartbeats units:
   - A (vstepR as is) 1,020,739. The eight buf loads cost 645,637, growing with their offset chain's depth (4.6k at depth 0 to
     221k at depth 7, quadratic). The eight table loads cost 110,330, and the other 89 steps 264,772.
   - B (no srcR_mopB, exact values) 751,346.
   - C (dead locals cleared each step) 871,937, so the locals are a minor share.
   The cuts tried here:
   - (1) a chain as ONE lemma, matched literally under with_reducible: one eval and one bound pair per chain, not one per link;
   - (2) the table index `0 + toInt` by one lemma, not simp;
   - (3) a prim-free head checked by the term `inRL_of_noPrim rfl` before any tactic;
   - (4) no srcR_mopB.
   F walks with stats and finishes the jump at 3,000,000. s4F is the REAL statement at the DEFAULT limit. -/
import Brownfield.S2B.SrcR
import Brownfield.GreenCrc32Cv

namespace Brownfield.SRCG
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

/-! ## (1) An offset chain as one lemma -/

theorem eval_add1 {a : Atom₂} {x : Int} (hx : Atom.eval a = some (.const (.int x))) :
    Atom.eval (.prim .add [a, .const (.int 1)] : Atom₂) = some (.const (.int (x + 1))) := by
  simp [Atom.eval, Atom.evalL, hx, VIRL1.constsOf, S₂, pInterp, Const.toL1, L1.Prim.interp, Const.ofL1]

/-- `a` with `+ 1` applied k times. -/
def addN (a : Atom₂) : Nat → Atom₂
  | 0 => a
  | k + 1 => .prim .add [addN a k, .const (.int 1)]

theorem eval_addN {a : Atom₂} {x : Int} (hx : Atom.eval a = some (.const (.int x))) :
    ∀ k : Nat, Atom.eval (addN a k) = some (.const (.int (x + k)))
  | 0 => by simpa [addN] using hx
  | k + 1 => by
      show Atom.eval (.prim .add [addN a k, .const (.int 1)] : Atom₂) = _
      rw [eval_add1 (eval_addN hx k)]
      have hc : x + (k : Int) + 1 = x + ((k + 1 : Nat) : Int) := by omega
      rw [hc]

theorem inR_addN (k : Nat) {a : Atom₂} {x : Int} (ha : Atom.InR₂ a) (hx : Atom.eval a = some (.const (.int x)))
    (h0 : inRange x = true) (hk : inRange (x + k) = true) : Atom.InR₂ (addN a k) := by
  simp only [inRange, decide_eq_true_eq] at h0 hk
  induction k with
  | zero => exact ha
  | succ j ih =>
    exact inR_add1 (ih ⟨by omega, by omega⟩) (eval_addN hx j) (inRange_of (by omega) (by omega))

theorem inR_chain2 {a : Atom₂} {x : Int} (ha : Atom.InR₂ a) (hx : Atom.eval a = some (.const (.int x)))
    (h0 : inRange x = true) (hk : inRange (x + 2) = true) :
    Atom.InR₂ ((.prim .add [(.prim .add [a, .const (.int 1)]), .const (.int 1)]) : Atom₂) :=
  inR_addN 2 ha hx h0 hk

theorem inR_chain3 {a : Atom₂} {x : Int} (ha : Atom.InR₂ a) (hx : Atom.eval a = some (.const (.int x)))
    (h0 : inRange x = true) (hk : inRange (x + 3) = true) :
    Atom.InR₂ ((.prim .add [(.prim .add [(.prim .add [a, .const (.int 1)]), .const (.int 1)]), .const (.int 1)]) : Atom₂) :=
  inR_addN 3 ha hx h0 hk

theorem inR_chain4 {a : Atom₂} {x : Int} (ha : Atom.InR₂ a) (hx : Atom.eval a = some (.const (.int x)))
    (h0 : inRange x = true) (hk : inRange (x + 4) = true) :
    Atom.InR₂ ((.prim .add [(.prim .add [(.prim .add [(.prim .add [a, .const (.int 1)]), .const (.int 1)]), .const (.int 1)]), .const (.int 1)]) : Atom₂) :=
  inR_addN 4 ha hx h0 hk

theorem inR_chain5 {a : Atom₂} {x : Int} (ha : Atom.InR₂ a) (hx : Atom.eval a = some (.const (.int x)))
    (h0 : inRange x = true) (hk : inRange (x + 5) = true) :
    Atom.InR₂ ((.prim .add [(.prim .add [(.prim .add [(.prim .add [(.prim .add [a, .const (.int 1)]), .const (.int 1)]), .const (.int 1)]), .const (.int 1)]), .const (.int 1)]) : Atom₂) :=
  inR_addN 5 ha hx h0 hk

theorem inR_chain6 {a : Atom₂} {x : Int} (ha : Atom.InR₂ a) (hx : Atom.eval a = some (.const (.int x)))
    (h0 : inRange x = true) (hk : inRange (x + 6) = true) :
    Atom.InR₂ ((.prim .add [(.prim .add [(.prim .add [(.prim .add [(.prim .add [(.prim .add [a, .const (.int 1)]), .const (.int 1)]), .const (.int 1)]), .const (.int 1)]), .const (.int 1)]), .const (.int 1)]) : Atom₂) :=
  inR_addN 6 ha hx h0 hk

theorem inR_chain7 {a : Atom₂} {x : Int} (ha : Atom.InR₂ a) (hx : Atom.eval a = some (.const (.int x)))
    (h0 : inRange x = true) (hk : inRange (x + 7) = true) :
    Atom.InR₂ ((.prim .add [(.prim .add [(.prim .add [(.prim .add [(.prim .add [(.prim .add [(.prim .add [a, .const (.int 1)]), .const (.int 1)]), .const (.int 1)]), .const (.int 1)]), .const (.int 1)]), .const (.int 1)]), .const (.int 1)]) : Atom₂) :=
  inR_addN 7 ha hx h0 hk

theorem inR_chain8 {a : Atom₂} {x : Int} (ha : Atom.InR₂ a) (hx : Atom.eval a = some (.const (.int x)))
    (h0 : inRange x = true) (hk : inRange (x + 8) = true) :
    Atom.InR₂ ((.prim .add [(.prim .add [(.prim .add [(.prim .add [(.prim .add [(.prim .add [(.prim .add [(.prim .add [a, .const (.int 1)]), .const (.int 1)]), .const (.int 1)]), .const (.int 1)]), .const (.int 1)]), .const (.int 1)]), .const (.int 1)]), .const (.int 1)]) : Atom₂) :=
  inR_addN 8 ha hx h0 hk

/-! ## (2) The table index -/

theorem inR_zadd_toInt (x : BitVec Width.w64.n) :
    Atom.InR₂ (.prim .add [.const (.int 0), .const (.int x.toInt)] : Atom₂) := by
  have he : Atom.eval (.prim .add [.const (.int 0), .const (.int x.toInt)] : Atom₂) = some (.const (.int (0 + x.toInt))) := by
    simp [Atom.eval, Atom.evalL, VIRL1.constsOf, S₂, pInterp, Const.toL1, L1.Prim.interp, Const.ofL1]
  show (True ∧ True ∧ True) ∧
    ∀ v, Atom.eval (.prim .add [.const (.int 0), .const (.int x.toInt)] : Atom₂) = some v → Atom.inR₂ v
  refine ⟨⟨trivial, trivial, trivial⟩, fun v hv => ?_⟩
  rw [he] at hv; cases hv
  show inRange (0 + x.toInt) = true
  rw [zero_add]; exact inR_toIntW x

/-! ## The side-goal tactic and the stepper with the cuts -/

macro "hinrF" "[" hs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| first
  | with_reducible exact inRL_of_noPrim (by decide)
  | with_reducible exact inR_of_noPrim (by decide)
  | (repeat' (first | with_reducible exact inR_of_noPrim (by decide) | with_reducible exact inRL_of_noPrim (by decide) | with_reducible refine inR_pair ?_ ?_ | with_reducible refine inR_fst ?_ | with_reducible refine inR_snd ?_ | with_reducible refine inRL_cons ?_ ?_ | with_reducible refine inR_chain8 ?_ ?_ ?_ ?_ | with_reducible refine inR_chain7 ?_ ?_ ?_ ?_ | with_reducible refine inR_chain6 ?_ ?_ ?_ ?_ | with_reducible refine inR_chain5 ?_ ?_ ?_ ?_ | with_reducible refine inR_chain4 ?_ ?_ ?_ ?_ | with_reducible refine inR_chain3 ?_ ?_ ?_ ?_ | with_reducible refine inR_chain2 ?_ ?_ ?_ ?_ | with_reducible refine inR_add1 ?_ ?_ ?_ | with_reducible exact inR_zadd_toInt _ | exact inRange_of (by omega) (by omega) | rfl)
     all_goals ((simp only [Tm.HeadInR, Atom.InR₂, Atom.InRL₂,
  Atom.subst, Atom.substL, true_and, and_true, and_self, $hs,*]) <;> (simp (disch := omega) [Tm.HeadInR, Atom.InR₂,
  Atom.InRL₂, Atom.inR₂, Atom.eval, Atom.evalL, VIRL1.constsOf, S₂, pInterp, Const.toL1, L1.Prim.interp, Const.ofL1, Atom.subst,
  Atom.substL, inRange_of, inR_toIntW, $hs,*]))))

macro "vstepRF" : tactic => `(tactic| first
  | refine srcR_letRet rfl (inR_of_noPrim rfl) ?_
  | refine srcR_letRet rfl (by hinrF [Atom.InR₂]) ?_
  | refine srcR_mop rfl rfl (inRL_of_noPrim rfl) ?_
  | refine srcR_mop rfl rfl (by hinrF [Atom.InR₂]) ?_
  | (refine srcR_ite_true rfl ?_ (by hinrF [Atom.InR₂]) ?_; (simp [S₂, Const.toBool, Const.ofL1, Cmp.ap, Width.n, BitVec.ult, BitVec.ule] <;> vomega))
  | (refine srcR_ite_false rfl ?_ (by hinrF [Atom.InR₂]) ?_; (simp [S₂, Const.toBool, Const.ofL1, Cmp.ap, Width.n, BitVec.ult, BitVec.ule] <;> vomega))
  | refine srcR_ld rfl (inRL_of_noPrim rfl) (fun _ => ?_)
  | refine srcR_ld rfl (by hinrF [Atom.InR₂]) (fun _ => ?_)
  | fail "vstepRF: no in-block rule applies")

syntax "vrunRF " ident : tactic
macro_rules
  | `(tactic| vrunRF $h) => `(tactic| ((try vnorm $h); repeat (any_goals (vstepRF; try vnorm $h))))

def SRCv (_b _t : Int) (_B : Nat) (σ : Store) (k : Nat) (c l rv ca la : BitVec 64) (o : Int) : Prop :=
  SrcInRange (.app FatCv (sC k c l rv ca la o _b _t), σ)

theorem goR {σ : Store} {a v : Atom₂} {c : Code} (k : Nat) (ha : Atom.eval a = some v)
    (hv : Atom.eval (.fst (Atom.subst v 0 FatCv)) = some (.const (.int k)))
    (hb : (splitN 64 tl_crc32_cv_body).1[k]? = some c)
    (h : SrcInRange (((raiseT c).subst 0 v).subst 0 FatCv, σ))
    (hI : Atom.InR₂ (Atom.subst v 0 FatCv) := by hinr [Brownfield.CR.sC, Brownfield.CR.bv])
    (hA : Atom.InR₂ a := by hinr [Brownfield.CR.sC, Brownfield.CR.bv]) : SrcInRange (.app FatCv a, σ) :=
  enterR k cv_chain ha hv hb hI hA h

theorem jRF {σ : Store} {a a' v : Atom₂} (h : SrcInRange (.app FatCv a', σ)) (ha : Atom.eval a = some v)
    (ha' : Atom.eval a' = some v) (hA : Atom.InR₂ a := by hinrF [Brownfield.CR.sC, Brownfield.CR.bv]) :
    SrcInRange (.app FatCv a, σ) :=
  jumpR h ha ha' hA

/-! ## G: one buf load (step 29, chain depth 2) and the jump (depth 8), instrumented from inside -/

set_option maxHeartbeats 3000000 in
example (b t : Int) (B : Nat) (σ : Store) (hB : B ≤ 2 ^ 60) (len : Int) (hL : len ≤ B) (c l rv ca la : BitVec 64) (o : Int)
    (h8 : 8 ≤ la.toNat) (ho : 0 ≤ o) (hinv : o + la.toNat = len)
    (ih : ∀ (ca' la' : BitVec 64) (o' : Int), la'.toNat < la.toNat → 0 ≤ o' → o' + la'.toNat = len →
      SRCv b t B σ 3 c l rv ca' la' o') :
    SRCv b t B σ 4 c l rv ca la o := by
  unfold SRCv; refine goR 4 rfl rfl rfl ?_
  (try vnorm FatCv_subst)
  iterate 29 (vstepRF; (try vnorm FatCv_subst))
  vstat "G29 pre"
  refine srcR_ld rfl ?_ (fun _ => ?_)
  · vstat "G29 after refine+hvs"
    trace_state
    refine inRL_cons ?_ (inRL_cons ?_ ?_)
    · exact inR_of_noPrim rfl
    rotate_left
    · trivial
    · vstat "G29 chain goal"
      first
        | (with_reducible refine inR_chain2 ?_ ?_ ?_ ?_; vstat "G29 MATCH chain2 reducible")
        | (refine inR_chain2 ?_ ?_ ?_ ?_; vstat "G29 MATCH chain2 default")
        | vstat "G29 NOMATCH chain2"
      all_goals (first | exact inR_of_noPrim rfl | rfl | exact inRange_of (by omega) (by omega) | skip)
      vstat "G29 chain side goals done"
      all_goals sorry
  · vstat "G29 cont pre-vnorm"
    (try vnorm FatCv_subst)
    vstat "G29 cont post-vnorm"
    sorry

set_option maxHeartbeats 3000000 in
example (b t : Int) (B : Nat) (σ : Store) (hB : B ≤ 2 ^ 60) (len : Int) (hL : len ≤ B) (c l rv ca la : BitVec 64) (o : Int)
    (h8 : 8 ≤ la.toNat) (ho : 0 ≤ o) (hinv : o + la.toNat = len)
    (ih : ∀ (ca' la' : BitVec 64) (o' : Int), la'.toNat < la.toNat → 0 ≤ o' → o' + la'.toNat = len →
      SRCv b t B σ 3 c l rv ca' la' o') :
    SRCv b t B σ 4 c l rv ca la o := by
  unfold SRCv; refine goR 4 rfl rfl rfl ?_
  (try vnorm FatCv_subst)
  iterate 105 (vstepRF; (try vnorm FatCv_subst))
  vstat "GJ walked"
  refine jumpR (ih _ _ _ ?_ (by omega) ?_) rfl rfl ?_
  · sorry
  · sorry
  · vstat "GJ hA goal"
    trace_state
    repeat' (first | with_reducible exact inR_of_noPrim (by decide) | with_reducible refine inR_pair ?_ ?_ | with_reducible refine inR_fst ?_ | with_reducible refine inR_snd ?_)
    vstat "GJ after structure"
    all_goals (first
      | (with_reducible refine inR_chain8 ?_ ?_ ?_ ?_; vstat "GJ MATCH chain8 reducible")
      | (refine inR_chain8 ?_ ?_ ?_ ?_; vstat "GJ MATCH chain8 default")
      | vstat "GJ NOMATCH chain8")
    all_goals (first | exact inR_of_noPrim rfl | rfl | exact inRange_of (by omega) (by omega) | skip)
    vstat "GJ side goals done"
    all_goals sorry

end Brownfield.SRCG
