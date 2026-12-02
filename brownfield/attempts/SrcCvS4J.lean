/- bf-240 PROBE (row 574, the 128th head): the whole stage-2 file on the measured stepper at the DEFAULT limit. bf-239's walk of block 4 was 247,954; here block 4 is CUT after 55 bindings (s4 + s4b). -/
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

namespace Brownfield.SRCJ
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

theorem inR_chainE1 {a : Atom₂} (ha : Atom.InR₂ a)
    (h : ∃ x : Int, Atom.eval a = some (.const (.int x)) ∧ inRange x = true ∧ inRange (x + 1) = true) :
    Atom.InR₂ ((.prim .add [a, .const (.int 1)]) : Atom₂) := by
  obtain ⟨x, hx, h0, hk⟩ := h
  exact inR_addN 1 ha hx h0 hk

theorem inR_chainE2 {a : Atom₂} (ha : Atom.InR₂ a)
    (h : ∃ x : Int, Atom.eval a = some (.const (.int x)) ∧ inRange x = true ∧ inRange (x + 2) = true) :
    Atom.InR₂ ((.prim .add [(.prim .add [a, .const (.int 1)]), .const (.int 1)]) : Atom₂) := by
  obtain ⟨x, hx, h0, hk⟩ := h
  exact inR_addN 2 ha hx h0 hk

theorem inR_chainE3 {a : Atom₂} (ha : Atom.InR₂ a)
    (h : ∃ x : Int, Atom.eval a = some (.const (.int x)) ∧ inRange x = true ∧ inRange (x + 3) = true) :
    Atom.InR₂ ((.prim .add [(.prim .add [(.prim .add [a, .const (.int 1)]), .const (.int 1)]), .const (.int 1)]) : Atom₂) := by
  obtain ⟨x, hx, h0, hk⟩ := h
  exact inR_addN 3 ha hx h0 hk

theorem inR_chainE4 {a : Atom₂} (ha : Atom.InR₂ a)
    (h : ∃ x : Int, Atom.eval a = some (.const (.int x)) ∧ inRange x = true ∧ inRange (x + 4) = true) :
    Atom.InR₂ ((.prim .add [(.prim .add [(.prim .add [(.prim .add [a, .const (.int 1)]), .const (.int 1)]), .const (.int 1)]), .const (.int 1)]) : Atom₂) := by
  obtain ⟨x, hx, h0, hk⟩ := h
  exact inR_addN 4 ha hx h0 hk

theorem inR_chainE5 {a : Atom₂} (ha : Atom.InR₂ a)
    (h : ∃ x : Int, Atom.eval a = some (.const (.int x)) ∧ inRange x = true ∧ inRange (x + 5) = true) :
    Atom.InR₂ ((.prim .add [(.prim .add [(.prim .add [(.prim .add [(.prim .add [a, .const (.int 1)]), .const (.int 1)]), .const (.int 1)]), .const (.int 1)]), .const (.int 1)]) : Atom₂) := by
  obtain ⟨x, hx, h0, hk⟩ := h
  exact inR_addN 5 ha hx h0 hk

theorem inR_chainE6 {a : Atom₂} (ha : Atom.InR₂ a)
    (h : ∃ x : Int, Atom.eval a = some (.const (.int x)) ∧ inRange x = true ∧ inRange (x + 6) = true) :
    Atom.InR₂ ((.prim .add [(.prim .add [(.prim .add [(.prim .add [(.prim .add [(.prim .add [a, .const (.int 1)]), .const (.int 1)]), .const (.int 1)]), .const (.int 1)]), .const (.int 1)]), .const (.int 1)]) : Atom₂) := by
  obtain ⟨x, hx, h0, hk⟩ := h
  exact inR_addN 6 ha hx h0 hk

theorem inR_chainE7 {a : Atom₂} (ha : Atom.InR₂ a)
    (h : ∃ x : Int, Atom.eval a = some (.const (.int x)) ∧ inRange x = true ∧ inRange (x + 7) = true) :
    Atom.InR₂ ((.prim .add [(.prim .add [(.prim .add [(.prim .add [(.prim .add [(.prim .add [(.prim .add [a, .const (.int 1)]), .const (.int 1)]), .const (.int 1)]), .const (.int 1)]), .const (.int 1)]), .const (.int 1)]), .const (.int 1)]) : Atom₂) := by
  obtain ⟨x, hx, h0, hk⟩ := h
  exact inR_addN 7 ha hx h0 hk

theorem inR_chainE8 {a : Atom₂} (ha : Atom.InR₂ a)
    (h : ∃ x : Int, Atom.eval a = some (.const (.int x)) ∧ inRange x = true ∧ inRange (x + 8) = true) :
    Atom.InR₂ ((.prim .add [(.prim .add [(.prim .add [(.prim .add [(.prim .add [(.prim .add [(.prim .add [(.prim .add [a, .const (.int 1)]), .const (.int 1)]), .const (.int 1)]), .const (.int 1)]), .const (.int 1)]), .const (.int 1)]), .const (.int 1)]), .const (.int 1)]) : Atom₂) := by
  obtain ⟨x, hx, h0, hk⟩ := h
  exact inR_addN 8 ha hx h0 hk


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
  | (repeat' (first | with_reducible exact inR_of_noPrim (by decide) | with_reducible exact inRL_of_noPrim (by decide) | with_reducible refine inR_pair ?_ ?_ | with_reducible refine inR_fst ?_ | with_reducible refine inR_snd ?_ | with_reducible refine inRL_cons ?_ ?_ | with_reducible refine inR_chainE8 ?_ ?_ | with_reducible refine inR_chainE7 ?_ ?_ | with_reducible refine inR_chainE6 ?_ ?_ | with_reducible refine inR_chainE5 ?_ ?_ | with_reducible refine inR_chainE4 ?_ ?_ | with_reducible refine inR_chainE3 ?_ ?_ | with_reducible refine inR_chainE2 ?_ ?_ | with_reducible refine inR_chainE1 ?_ ?_ | ((with_reducible show Exists _); exact ⟨_, rfl, inRange_of (by omega) (by omega), inRange_of (by omega) (by omega)⟩) | with_reducible exact inR_zadd_toInt _ | exact inRange_of (by omega) (by omega) | rfl)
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

theorem goRR {σ : Store} {a v : Atom₂} (ha : Atom.eval a = some v)
    (hv : Atom.eval (.fst (Atom.subst v 0 FatCv)) = some (.const (.int 9)))
    (h : SrcInRange (((raiseT cRet).subst 0 v).subst 0 FatCv, σ))
    (hI : Atom.InR₂ (Atom.subst v 0 FatCv) := by hinr [Brownfield.CR.sC, Brownfield.CR.bv])
    (hA : Atom.InR₂ a := by hinr [Brownfield.CR.sC, Brownfield.CR.bv]) : SrcInRange (.app FatCv a, σ) := by
  rw [← cv_default] at h
  exact enter_defaultR 9 cv_chain ha hv rfl hI hA h

/-! ## The cut of block 4 -/

/-- Close an open term: substitute for index 0, then for the new index 0, … (Y5's `substAll`). -/
def substSeq : List Atom₂ → Tm₂ → Tm₂
  | [], e => e
  | v :: vs, e => substSeq vs (e.subst 0 v)

/-- T's block 4 after its first 55 bindings, free indices renumbered to the six live ones (0–2: the buf cap, the shifted
    crc, the crc; 3: binding 0's la − 8; 4: the state; 5: the fix atom). GENERATED by tools/split_block_cv.py 4 55. -/
def b4tail : Code :=
  (.letOp .load [(.var 0), (.prim .add [(.prim .add [(.prim .add [(.prim .add [(.fst (.snd (.snd (.snd (.snd (.snd (.snd (.var 4)))))))), (.const (.int 1))]), (.const (.int 1))]), (.const (.int 1))]), (.const (.int 1))])] (.letOp (.m (.ofInt .w8)) [(.var 0)] (.letOp (.m (.zext .p8_64)) [(.var 0)] (.letOp (.m (.bin .xor .w64)) [(.var 5), (.var 0)] (.letOp (.m (.bin .and .w64)) [(.var 0), (.const (.bits .w64 (BitVec.ofNat Width.w64.n 255)))] (.letOp (.m (.toIntS .w64)) [(.var 0)] (.letE (.ret (.fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.var 10))))))))))) (.letOp .load [(.var 0), (.prim .add [(.const (.int 0)), (.var 1)])] (.letOp (.m (.ofInt .w32)) [(.var 0)] (.letOp (.m (.zext .p32_64)) [(.var 0)] (.letOp (.m (.bin .xor .w64)) [(.var 11), (.var 0)] (.letOp (.m (.chk .lshr .w64)) [(.var 0), (.const (.bits .w64 (BitVec.ofNat Width.w64.n 8)))] (.letE (.ret (.fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.var 16)))))))))) (.letOp .load [(.var 0), (.prim .add [(.prim .add [(.prim .add [(.prim .add [(.prim .add [(.fst (.snd (.snd (.snd (.snd (.snd (.snd (.var 17)))))))), (.const (.int 1))]), (.const (.int 1))]), (.const (.int 1))]), (.const (.int 1))]), (.const (.int 1))])] (.letOp (.m (.ofInt .w8)) [(.var 0)] (.letOp (.m (.zext .p8_64)) [(.var 0)] (.letOp (.m (.bin .xor .w64)) [(.var 5), (.var 0)] (.letOp (.m (.bin .and .w64)) [(.var 0), (.const (.bits .w64 (BitVec.ofNat Width.w64.n 255)))] (.letOp (.m (.toIntS .w64)) [(.var 0)] (.letE (.ret (.fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.var 23))))))))))) (.letOp .load [(.var 0), (.prim .add [(.const (.int 0)), (.var 1)])] (.letOp (.m (.ofInt .w32)) [(.var 0)] (.letOp (.m (.zext .p32_64)) [(.var 0)] (.letOp (.m (.bin .xor .w64)) [(.var 11), (.var 0)] (.letOp (.m (.chk .lshr .w64)) [(.var 0), (.const (.bits .w64 (BitVec.ofNat Width.w64.n 8)))] (.letE (.ret (.fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.var 29)))))))))) (.letOp .load [(.var 0), (.prim .add [(.prim .add [(.prim .add [(.prim .add [(.prim .add [(.prim .add [(.fst (.snd (.snd (.snd (.snd (.snd (.snd (.var 30)))))))), (.const (.int 1))]), (.const (.int 1))]), (.const (.int 1))]), (.const (.int 1))]), (.const (.int 1))]), (.const (.int 1))])] (.letOp (.m (.ofInt .w8)) [(.var 0)] (.letOp (.m (.zext .p8_64)) [(.var 0)] (.letOp (.m (.bin .xor .w64)) [(.var 5), (.var 0)] (.letOp (.m (.bin .and .w64)) [(.var 0), (.const (.bits .w64 (BitVec.ofNat Width.w64.n 255)))] (.letOp (.m (.toIntS .w64)) [(.var 0)] (.letE (.ret (.fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.var 36))))))))))) (.letOp .load [(.var 0), (.prim .add [(.const (.int 0)), (.var 1)])] (.letOp (.m (.ofInt .w32)) [(.var 0)] (.letOp (.m (.zext .p32_64)) [(.var 0)] (.letOp (.m (.bin .xor .w64)) [(.var 11), (.var 0)] (.letOp (.m (.chk .lshr .w64)) [(.var 0), (.const (.bits .w64 (BitVec.ofNat Width.w64.n 8)))] (.letE (.ret (.fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.var 42)))))))))) (.letOp .load [(.var 0), (.prim .add [(.prim .add [(.prim .add [(.prim .add [(.prim .add [(.prim .add [(.prim .add [(.fst (.snd (.snd (.snd (.snd (.snd (.snd (.var 43)))))))), (.const (.int 1))]), (.const (.int 1))]), (.const (.int 1))]), (.const (.int 1))]), (.const (.int 1))]), (.const (.int 1))]), (.const (.int 1))])] (.letOp (.m (.ofInt .w8)) [(.var 0)] (.letOp (.m (.zext .p8_64)) [(.var 0)] (.letOp (.m (.bin .xor .w64)) [(.var 5), (.var 0)] (.letOp (.m (.bin .and .w64)) [(.var 0), (.const (.bits .w64 (BitVec.ofNat Width.w64.n 255)))] (.letOp (.m (.toIntS .w64)) [(.var 0)] (.letE (.ret (.fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.var 49))))))))))) (.letOp .load [(.var 0), (.prim .add [(.const (.int 0)), (.var 1)])] (.letOp (.m (.ofInt .w32)) [(.var 0)] (.letOp (.m (.zext .p32_64)) [(.var 0)] (.letOp (.m (.bin .xor .w64)) [(.var 11), (.var 0)] (.app (.var 55) (.pair (.const (.int 3)) (.pair (.fst (.snd (.var 54))) (.pair (.fst (.snd (.snd (.var 54)))) (.pair (.fst (.snd (.snd (.snd (.var 54))))) (.pair (.var 0) (.pair (.var 53) (.pair (.prim .add [(.prim .add [(.prim .add [(.prim .add [(.prim .add [(.prim .add [(.prim .add [(.prim .add [(.fst (.snd (.snd (.snd (.snd (.snd (.snd (.var 54)))))))), (.const (.int 1))]), (.const (.int 1))]), (.const (.int 1))]), (.const (.int 1))]), (.const (.int 1))]), (.const (.int 1))]), (.const (.int 1))]), (.const (.int 1))]) (.pair (.fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.var 54))))))))) (.pair (.fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.var 54)))))))))) (.const (.int 0))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

section
variable (b t : Int) (B : Nat) (σ : Store) (hB : B ≤ 2 ^ 60)
include hB

theorem s9 (c l rv ca la : BitVec 64) (o : Int) : SRCv b t B σ 9 c l rv ca la o := by
  unfold SRCv; refine goRR rfl rfl ?_; vnorm FatCv_subst
  exact srcR_ret (by hinr [raiseA, FatCv_subst])

theorem s8 (c l rv ca la : BitVec 64) (o : Int) : SRCv b t B σ 8 c l rv ca la o := by
  unfold SRCv; refine goR 8 rfl rfl rfl ?_; vrunRF FatCv_subst
  exact jRF (s9 b t B σ hB _ _ _ _ _ _) rfl rfl

/-- The tail `while (len)` (blocks 6, 7): o + la = len0. -/
theorem s6 (len : Int) (hL : len ≤ B) (c l rv : BitVec 64) :
    ∀ (k : Nat) (ca la : BitVec 64) (o : Int), k = la.toNat → 0 ≤ o → o + la.toNat = len →
      SRCv b t B σ 6 c l rv ca la o := by
  intro k
  induction k with
  | zero =>
    intro ca la o hk ho hinv
    unfold SRCv; refine goR 6 rfl rfl rfl ?_; vrunRF FatCv_subst
    exact jRF (s8 b t B σ hB _ _ _ _ _ _) rfl rfl
  | succ k ih =>
    intro ca la o hk ho hinv
    unfold SRCv; refine goR 6 rfl rfl rfl ?_; vrunRF FatCv_subst
    refine goR 7 rfl rfl rfl ?_; vrunRF FatCv_subst
    refine jRF (ih _ _ _ ?_ (by omega) ?_) rfl rfl
    · show k = (la + 18446744073709551615#64).toNat
      rw [toNat_dec64 la (by omega)]; omega
    · show _ + ((la + 18446744073709551615#64).toNat : Int) = len
      rw [toNat_dec64 la (by omega)]; omega

/-- Block 4 (the unrolled DO8 body), its LAST 50 bindings and the jump, in their own declaration (bf-239: the whole block walked
    247,954 heartbeats, over one declaration's 200,000). The configuration after the first 55 bindings (four rounds) is
    `substSeq vs (raiseT b4tail)`: b4tail is T's block 4 after 55 bindings, sliced from T's bytes with its free indices renumbered
    to the six live ones (tools/split_block_cv.py). The two crc words that cross the cut are ANY words (srcR_mopB's erasure). -/
theorem s4b (len : Int) (hL : len ≤ B) (c l rv ca la : BitVec 64) (o : Int) (h8 : 8 ≤ la.toNat) (ho : 0 ≤ o)
    (hinv : o + la.toNat = len)
    (ih : ∀ (ca' la' : BitVec 64) (o' : Int), la'.toNat < la.toNat → 0 ≤ o' → o' + la'.toNat = len →
      SRCv b t B σ 3 c l rv ca' la' o')
    (y₁ y₂ : BitVec Width.w64.n) :
    SrcInRange (substSeq [.const (.cap b), .const (.bits .w64 y₂), .const (.bits .w64 y₁), .const (.bits .w64 (la - 8#64)),
      sC 4 c l rv ca la o b t, FatCv] (raiseT b4tail), σ) := by
  simp only [substSeq, b4tail, Brownfield.CR.sC, Brownfield.CR.bv]
  vrunRF FatCv_subst
  refine jRF (ih _ _ _ ?_ (by omega) ?_) rfl rfl
  · show (la - 8#64).toNat < la.toNat
    rw [toNat_sub64 la 8 (by omega) h8]; omega
  · show _ + ((la - 8#64).toNat : Int) = len
    rw [toNat_sub64 la 8 (by omega) h8]; omega

/-- Block 4's first 55 bindings (four rounds), then `s4b`. The two crc words that cross the cut are taken by srcR_mopB
    (named y₁ y₂); the bridge normalises s4b's statement and must meet this walk's configuration exactly. -/
theorem s4 (len : Int) (hL : len ≤ B) (c l rv ca la : BitVec 64) (o : Int) (h8 : 8 ≤ la.toNat) (ho : 0 ≤ o)
    (hinv : o + la.toNat = len)
    (ih : ∀ (ca' la' : BitVec 64) (o' : Int), la'.toNat < la.toNat → 0 ≤ o' → o' + la'.toNat = len →
      SRCv b t B σ 3 c l rv ca' la' o') :
    SRCv b t B σ 4 c l rv ca la o := by
  unfold SRCv; refine goR 4 rfl rfl rfl ?_
  (try vnorm FatCv_subst)
  iterate 52 (vstepRF; (try vnorm FatCv_subst))
  refine srcR_mopB rfl rfl rfl (inRL_of_noPrim rfl) (fun y₁ => ?_); (try vnorm FatCv_subst)
  refine srcR_mopB rfl rfl rfl (inRL_of_noPrim rfl) (fun y₂ => ?_); (try vnorm FatCv_subst)
  vstepRF; (try vnorm FatCv_subst)
  have h := s4b b t B σ hB len hL c l rv ca la o h8 ho hinv ih y₁ y₂
  simp only [substSeq, b4tail, Brownfield.CR.sC, Brownfield.CR.bv, raiseT, raiseA, raiseL, Tm.subst, Atom.subst,
    Atom.substL, Const.ofL1, Function.update_self, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff,
    FatCv_subst] at h
  exact h

/-- The unrolled `while (len >= 8)` (blocks 3, 4; exit 5 → 6): o + la = len0. -/
theorem s3 (len : Int) (hL : len ≤ B) (c l rv : BitVec 64) :
    ∀ (k : Nat) (ca la : BitVec 64) (o : Int), k = la.toNat → 0 ≤ o → o + la.toNat = len →
      SRCv b t B σ 3 c l rv ca la o := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro ca la o hk ho hinv
    unfold SRCv; refine goR 3 rfl rfl rfl ?_
    by_cases h8 : 8 ≤ la.toNat
    · vrunRF FatCv_subst
      refine jRF (s4 b t B σ hB len hL c l rv ca la o h8 ho hinv
        (fun ca' la' o' hlt ho' hinv' => ih la'.toNat (by omega) ca' la' o' rfl ho' hinv')) rfl rfl
    · vrunRF FatCv_subst
      refine goR 5 rfl rfl rfl ?_; vrunRF FatCv_subst
      exact jRF (s6 b t B σ hB len hL _ _ _ _ _ _ _ rfl (by omega) (by omega)) rfl rfl

/-- Block 0 (the folded null test), then block 2's pre-conditioning, then the unrolled loop at o = 0. -/
theorem s0 (len : Int) (hL : len ≤ B) (c l rv ca la : BitVec 64) (o : Int) (hl : (l.toNat : Int) = len) :
    SRCv b t B σ 0 c l rv ca la o := by
  unfold SRCv; refine goR 0 rfl rfl rfl ?_; vrunRF FatCv_subst
  refine goR 2 rfl rfl rfl ?_; vrunRF FatCv_subst
  exact jRF (s3 b t B σ hB len hL _ _ _ _ _ _ _ rfl (by omega) (by omega)) rfl rfl

end

/-- **crc32_cv_srcInRange.** The closed cap-var instance evaluates in-range atoms at every configuration of its ⟶₂ run, on every
    store, when the length word is at most 2⁶⁰ (crc32_cv_safe's entry, with the bound for hlen). -/
theorem crc32_cv_srcInRange (crc len b g : Int) (σ : Store) (hB : (BitVec.ofInt 64 len).toNat ≤ 2 ^ 60) :
    SrcInRange (eCv' crc b len g, σ) := by
  rw [eCv'_eq]
  vrunRF FatCv_subst
  exact jRF (s0 b g ((BitVec.ofInt 64 len).toNat) σ hB ((BitVec.ofInt 64 len).toNat) (by omega) _ _ _ _ _ _ (by rfl)) rfl rfl

end Brownfield.SRCJ

#print axioms Brownfield.SRCJ.s4b
#print axioms Brownfield.SRCJ.s4
#print axioms Brownfield.SRCJ.s3
#print axioms Brownfield.SRCJ.s0
#print axioms Brownfield.SRCJ.crc32_cv_srcInRange
