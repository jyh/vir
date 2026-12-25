/-
  [row 734 stage 3, PREDICTIONS-HARDENED-ZV-2: DERIVED from SrcZv.lean by exact renames for the HARDENED (`--poison-join`) term]
  STATUS-vir row 722 stage 3 (PREDICTIONS-CARES-SIZE-SRC ZR2, ZR3): cares_size_fixed's cap-var closed instance `eZj'` evaluates
  in-range atoms at EVERY configuration of its ⟶₂ run (`SrcInRange`), on every store in which name's region has length
  Ln ≤ 2⁶⁰. Nothing else is assumed: no cell value, no NoZ, no zero byte. The state carries n, a `bits 64` counter; block 1 reads
  it as an Int by `toIntS`, stepped by the source's own `toIntS64` move at n = ofInt 64 c, so the load's index is the Int c and its
  success (`srcR_ldR`) bounds c by Ln. One measure, (Ln − c).toNat, bounds the one loop: every pass loads name[c] at block 1
  before block 2 adds 1. The negated test (block 1) is split by SrcRN's `inR_not_const`. ONE block per declaration; each block
  lemma takes its successors as hypotheses; the loop assembles them in term mode. Jump states are read from T's term
  (tools/block_map.py, PREDICTIONS-CARES-SIZE-SRC). p1's SrcUp (row 705) is the template.
-/
import Brownfield.S2B.SrcRN
import Brownfield.S2B.SrcRJ
import Brownfield.GreenCaresSizeCvJ

namespace Brownfield.SRCZJ
open VIRC VIRL1 VIRL2 Brownfield Brownfield.SR Brownfield.SRS Brownfield.SRN Brownfield.ZJ
open Brownfield.CZ (sZ dRetZ)
open Brownfield.SU (bv)

/-- Block k's entry is in range from there on, on every store with region map R. -/
def SRZ (R : Finmap (fun _ : Int => Nat)) (name : Int) (k : Nat) (n : BitVec 64) : Prop :=
  ∀ σ : Store, σ.R = R → SrcInRange (.app FatZj (sZ k n name), σ)

theorem goR {σ : Store} {a v : Atom₂} {c : Code} (k : Nat) (ha : Atom.eval a = some v)
    (hv : Atom.eval (.fst (Atom.subst v 0 FatZj)) = some (.const (.int k)))
    (hb : (splitN 64 tl_cares_size_fixed_mcvj_body).1[k]? = some c)
    (h : SrcInRange (((raiseT c).subst 0 v).subst 0 FatZj, σ))
    (hI : Atom.InR₂ (Atom.subst v 0 FatZj) := by hinr [Brownfield.CZ.sZ, Brownfield.SU.bv])
    (hA : Atom.InR₂ a := by hinr [Brownfield.CZ.sZ, Brownfield.SU.bv]) : SrcInRange (.app FatZj a, σ) :=
  enterR k zj_chain ha hv hb hI hA h

theorem goRR {σ : Store} {a v : Atom₂} (ha : Atom.eval a = some v)
    (hv : Atom.eval (.fst (Atom.subst v 0 FatZj)) = some (.const (.int 3)))
    (h : SrcInRange (((raiseT dRetZ).subst 0 v).subst 0 FatZj, σ))
    (hI : Atom.InR₂ (Atom.subst v 0 FatZj) := by hinr [Brownfield.CZ.sZ, Brownfield.SU.bv])
    (hA : Atom.InR₂ a := by hinr [Brownfield.CZ.sZ, Brownfield.SU.bv]) : SrcInRange (.app FatZj a, σ) := by
  rw [← zj_default] at h
  exact enter_defaultR 3 zj_chain ha hv rfl hI hA h

theorem jR {σ : Store} {a a' v : Atom₂} (h : SrcInRange (.app FatZj a', σ)) (ha : Atom.eval a = some v)
    (ha' : Atom.eval a' = some v) (hA : Atom.InR₂ a := by hinr [Brownfield.CZ.sZ, Brownfield.SU.bv]) :
    SrcInRange (.app FatZj a, σ) :=
  jumpR h ha ha' hA

section
variable (R : Finmap (fun _ : Int => Nat)) (name : Int) (Ln : Nat) (hf : R.lookup name = some Ln) (hLn : Ln ≤ 2 ^ 60)
include hf hLn

/-- Block 3 (the default, while.end): `ret (n + 2)`. -/
theorem z3R (n : BitVec 64) : SRZ R name 3 n := by
  intro σ hσ
  refine goRR rfl rfl ?_; unfold dRetZ
  vrunRSN FatZj_subst
  all_goals first | exact srcR_ret (inR_of_noPrim rfl) | exact srcR_ret (by hinr [raiseA, FatZj_subst])

/-- Block 2 (while.body): `n + 1` at n = ofInt 64 c, back to block 1 at ofInt 64 (c + 1). -/
theorem z2R (c : Int) (H1 : ∀ n' : BitVec 64, n' = BitVec.ofInt 64 (c + 1) → SRZ R name 1 n') :
    SRZ R name 2 (BitVec.ofInt 64 c) := by
  intro σ hσ
  refine goR 2 rfl rfl rfl ?_; vrunRSN FatZj_subst
  exact jR (H1 _ (by rw [BitVec.ofInt_add]; rfl) _ (by assumption)) rfl rfl

/-- Block 1 (while.cond): `toIntS n` at n = ofInt 64 c (the source's `toIntS64` step), name[c] loaded (so c < Ln), a NEGATED
  test (`name[c] != 0`), split: block 2 or block 3. -/
theorem z1B (c : Int) (h0 : 0 ≤ c) (hcL : c ≤ (Ln : Int))
    (H2 : c < (Ln : Int) → SRZ R name 2 (BitVec.ofInt 64 c)) : SRZ R name 1 (BitVec.ofInt 64 c) := by
  intro σ hσ
  have h60 : Ln ≤ 1152921504606846976 := hLn
  refine goR 1 rfl rfl rfl ?_; vnorm FatZj_subst
  refine srcR_mop (vs := [bv (BitVec.ofInt 64 c)]) (c := .int c) rfl
    (by rw [bv, constsOf_one, Option.bind_some]; exact toIntS64 (by omega) (by omega)) (inRL_of_noPrim rfl) ?_
  vrunRSN FatZj_subst
  -- row 734: T's `--poison-join` statement (SrcRJ): its head is in range on both arms (the else arm stops at the load at −1),
  -- and it returns only 0 on σ (`pj_head_ret`), so the rest runs as in the plain term. No cell value is assumed.
  refine srcR_letE (srcR_iteB (by hinr [Atom.InR₂]) (srcR_ret (inR_of_noPrim rfl)) ?_) (fun a v σ' hs hv => ?_)
  · vrunRSN FatZj_subst
    all_goals first | exact srcR_ret (inR_of_noPrim rfl) | omega
  · obtain ⟨rfl, rfl⟩ := pj_head_ret hs
    cases hv
    vrunRSN FatZj_subst
    all_goals first
      | exact jR (H2 (by omega) _ (by assumption)) rfl rfl
      | exact jR (z3R R name Ln hf hLn _ _ (by assumption)) rfl rfl

/-- The loop at block 1, by strong induction on (Ln − c).toNat: a pass loads name[c] (c < Ln) and returns through block 2 at
  c + 1. No walking here: the block lemmas are assembled in term mode. -/
theorem z1R :
    ∀ (m : Nat) (n : BitVec 64) (c : Int), m = ((Ln : Int) - c).toNat → 0 ≤ c → c ≤ (Ln : Int) →
      n = BitVec.ofInt 64 c → SRZ R name 1 n := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro n c hm h0 hcL hn
    subst hn
    exact z1B R name Ln hf hLn c h0 hcL (fun hlt =>
      z2R R name Ln hf hLn c (fun n' hn' => ih _ (by omega) n' (c + 1) rfl (by omega) (by omega) hn'))

/-- Block 0 (entry): n := 0, then the loop. -/
theorem z0R (n : BitVec 64) : SRZ R name 0 n := by
  intro σ hσ
  refine goR 0 rfl rfl rfl ?_; vrunRSN FatZj_subst
  exact jR (z1R R name Ln hf hLn _ _ 0 rfl (Int.le_refl 0) (by omega) rfl _ (by assumption)) rfl rfl

end

/-- **cares_size_cvj_srcInRange.** cares_size_fixed's closed cap-var instance evaluates in-range atoms at every configuration of
    its ⟶₂ run, on every store in which name's region has length Ln ≤ 2⁶⁰. No cell value, no NoZ and no zero byte is assumed. -/
theorem cares_size_cvj_srcInRange (name : Int) (Ln : Nat) (σ : Store) (hf : σ.R.lookup name = some Ln)
    (hLn : Ln ≤ 2 ^ 63) : SrcInRange (eZj' name, σ) := by
  rw [eZj'_eq]
  exact jR (z0R σ.R name Ln hf hLn _ σ rfl) rfl rfl

end Brownfield.SRCZJ

#print axioms Brownfield.SRCZJ.z3R
#print axioms Brownfield.SRCZJ.z2R
#print axioms Brownfield.SRCZJ.z1B
#print axioms Brownfield.SRCZJ.z1R
#print axioms Brownfield.SRCZJ.z0R
#print axioms Brownfield.SRCZJ.cares_size_cvj_srcInRange
