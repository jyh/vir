/-
  [row 743 stage 3, PREDICTIONS-HARDENED-SJ-2: DERIVED from SrcSf.lean by tools/mk_sumcopy_fcvj_s3.py for the HARDENED sum_copy: two srcR_pj steps in y4R, 32 fill steps in y0R]
  STATUS-vir row 596 stage 3 (PREDICTIONS-SUMCOPY-SRC SC1–SC3, SC5): sum_copy's frame-cap closed instance `eSf'` evaluates in-range
  atoms at EVERY configuration of its ⟶₂ run (`SrcInRange`), on EVERY store, with no hypothesis. Its only int-valued prims are three
  `add [0, toIntS …]` (in range for every word); the two `addNsw` steps are kept from faulting by the counter alone (i < m ≤ 16, and
  each byte is the `zext` of an 8-bit word whatever the cell held). greenF's skeleton (blocks 0 → 1/2 → 3 → 4 → 5 → 3 … → 6, the loop
  by induction on (m − i).toNat) over SrcR/SrcRS's rules, SrcSv's dispatcher form. Both loads are the FORGETFUL `srcR_ld`.
-/
import Brownfield.S2B.SrcRS
import Brownfield.GreenSumCopyFcvJ
import Brownfield.S2B.StepJ

namespace Brownfield.SRCSFJ
open VIRC VIRL1 VIRL2 Brownfield Brownfield.SR Brownfield.SRS Brownfield.SFJ

/-- T's dispatcher for sum_copy's frame term is a `chain` of 6 tested blocks and a default (kernel-checked). -/
theorem sfj_chain : tl_sum_copy_fcvj_body = chain 0 (splitN 64 tl_sum_copy_fcvj_body).1 (splitN 64 tl_sum_copy_fcvj_body).2 := rfl

/-- The default, block 6: return s (read from the term by a paren-matching script, never typed from memory). -/
def sfjRet : Code := .ret (.fst (.snd (.snd (.snd (.var 0)))))
theorem sfj_default : (splitN 64 tl_sum_copy_fcvj_body).2 = sfjRet := rfl

/-- Block k's entry is in range from there on, on every store with region map R. -/
def SRF (R : Finmap (fun _ : Int => Nat)) (p pb : Int) (k : Nat) (n0 m s i : Int) : Prop :=
  ∀ σ : Store, σ.R = R → SrcInRange (.app FatF (stL k n0 m s i p pb), σ)

theorem goF {σ : Store} {a v : Atom₂} {c : Code} (k : Nat) (ha : Atom.eval a = some v)
    (hv : Atom.eval (.fst (Atom.subst v 0 FatF)) = some (.const (.int k)))
    (hb : (splitN 64 tl_sum_copy_fcvj_body).1[k]? = some c)
    (h : SrcInRange (((raiseT c).subst 0 v).subst 0 FatF, σ))
    (hI : Atom.InR₂ (Atom.subst v 0 FatF) := by hinr [stL, b32])
    (hA : Atom.InR₂ a := by hinr [stL, b32]) : SrcInRange (.app FatF a, σ) :=
  enterR k sfj_chain ha hv hb hI hA h

theorem goRet {σ : Store} {a v : Atom₂} (ha : Atom.eval a = some v)
    (hv : Atom.eval (.fst (Atom.subst v 0 FatF)) = some (.const (.int 6)))
    (h : SrcInRange (((raiseT sfjRet).subst 0 v).subst 0 FatF, σ))
    (hI : Atom.InR₂ (Atom.subst v 0 FatF) := by hinr [stL, b32])
    (hA : Atom.InR₂ a := by hinr [stL, b32]) : SrcInRange (.app FatF a, σ) := by
  rw [← sfj_default] at h
  exact enter_defaultR 6 sfj_chain ha hv rfl hI hA h

theorem jF {σ : Store} {a a' v : Atom₂} (h : SrcInRange (.app FatF a', σ)) (ha : Atom.eval a = some v)
    (ha' : Atom.eval a' = some v) (hA : Atom.InR₂ a := by hinr [stL, b32]) : SrcInRange (.app FatF a, σ) :=
  jumpR h ha ha' hA

/-- `zext i8 → i32` of ANY byte, as the `ofInt 32` of its value. -/
theorem setWidth8_32 (b : BitVec 8) : b.setWidth 32 = BitVec.ofInt 32 (b.toNat : Int) := by
  have hb : b.toNat < 256 := b.isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofInt]
  have : (b.toNat : Int) % ((2 ^ 32 : Nat) : Int) = (b.toNat : Int) := Int.emod_eq_of_lt (by omega) (by omega)
  rw [this]; omega

/-- `zext i8 → i32` of ANY byte, in TLOps' `ofInt 32` form (greenF's zext8_32 for a symbolic byte). -/
theorem zextByte (b : BitVec 8) :
    (MOp.zext .p8_32).apply [.bits .w8 b] = some (.bits .w32 (BitVec.ofInt 32 (b.toNat : Int))) := by
  show some (Const.bits .w32 (b.setWidth 32)) = _
  rw [setWidth8_32]

section
variable (R : Finmap (fun _ : Int => Nat)) (p pb : Int)

/-- Block 6, the default: `ret s`. -/
theorem y6R (n0 m s i : Int) : SRF R p pb 6 n0 m s i := by
  intro σ hσ
  refine goRet rfl rfl ?_
  unfold sfjRet; vnorm FatF_subst
  exact srcR_ret (inR_of_noPrim rfl)

/-- Block 5: i := i + 1 (chk addNsw, no fault since i ≤ 15), back to block 3. Its own declaration. -/
theorem y5R (n0 m s i : Int) (hi0 : 0 ≤ i) (hi15 : i ≤ 15) (h3 : SRF R p pb 3 n0 m s (i + 1)) : SRF R p pb 5 n0 m s i := by
  intro σ hσ
  refine goF 5 rfl rfl rfl ?_
  vnorm FatF_subst
  refine srcR_mop (vs := [b32 i, .const (.bits .w32 (BitVec.ofNat Width.w32.n 1))]) (c := .bits .w32 (BitVec.ofInt 32 (i + 1))) rfl
    (by rw [b32, constsOf_two, Option.bind_some]
        exact addNsw32 (b := 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) (inRL_of_noPrim rfl) ?_
  vnorm FatF_subst
  exact jF (h3 σ hσ) rfl rfl

/-- Block 4: src[i] (any int: the forgetful load), its byte stored to buf[i], buf[i] read back (any int), s := s + byte. The
  address adds are `0 + toIntS …`, in range for every word. Its own declaration. -/
theorem y4R (n0 m s i : Int) (hs0 : 0 ≤ s) (hs1 : s ≤ 3825)
    (h5 : ∀ b : BitVec 8, SRF R p pb 5 n0 m (s + (b.toNat : Int)) i) : SRF R p pb 4 n0 m s i := by
  intro σ hσ
  refine goF 4 rfl rfl rfl ?_
  vnorm FatF_subst
  (vstepRS; try vnorm FatF_subst)
  (vstepRS; try vnorm FatF_subst)
  (vstepRS; try vnorm FatF_subst)
  (vstepRS; try vnorm FatF_subst)
  -- row 743: T's poison statement after the load: one srcR_pj step (its test in range; its else branch, the load at −1,
  -- by vrunRSNJ), then the plain sequence
  refine Brownfield.SR.srcR_pj (by hinr [Atom.InR₂]) (by vrunRSNJ FatF_subst) ?_
  try vnorm FatF_subst
  (vstepRS; try vnorm FatF_subst)
  (vstepRS; try vnorm FatF_subst)
  (vstepRS; try vnorm FatF_subst)
  (vstepRS; try vnorm FatF_subst)
  (vstepRS; try vnorm FatF_subst)
  (vstepRS; try vnorm FatF_subst)
  (vstepRS; try vnorm FatF_subst)
  (vstepRS; try vnorm FatF_subst)
  (vstepRS; try vnorm FatF_subst)
  (vstepRS; try vnorm FatF_subst)
  -- row 743: T's poison statement after the load: one srcR_pj step (its test in range; its else branch, the load at −1,
  -- by vrunRSNJ), then the plain sequence
  refine Brownfield.SR.srcR_pj (by hinr [Atom.InR₂]) (by vrunRSNJ FatF_subst) ?_
  try vnorm FatF_subst
  (vstepRS; try vnorm FatF_subst)
  rename_i n1 σ' hσ' n2
  refine srcR_mop (c := .bits .w32 (BitVec.ofInt 32 ((BitVec.ofInt 8 n2).toNat : Int))) rfl ?_ (inRL_of_noPrim rfl) ?_
  · simp only [constsOf_one, Option.bind_some]
    exact zextByte (BitVec.ofInt 8 n2)
  vnorm FatF_subst
  refine srcR_mop (vs := [b32 s, .const (.bits .w32 (BitVec.ofInt 32 ((BitVec.ofInt 8 n2).toNat : Int)))])
    (c := .bits .w32 (BitVec.ofInt 32 (s + ((BitVec.ofInt 8 n2).toNat : Int)))) rfl ?_ (inRL_of_noPrim rfl) ?_
  · have hb : (BitVec.ofInt 8 n2).toNat < 256 := (BitVec.ofInt 8 n2).isLt
    rw [b32, constsOf_two, Option.bind_some]
    exact addNsw32 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  vnorm FatF_subst
  exact jF (h5 (BitVec.ofInt 8 n2) σ' hσ') rfl rfl

/-- The loop from block 3 by induction on the remaining trips k = (m − i).toNat. -/
theorem y3R (n0 m : Int) (hm1 : -2147483648 ≤ m) (hm16 : m ≤ 16) :
    ∀ (k : Nat) (i s : Int), k = (m - i).toNat → 0 ≤ i → i ≤ 16 → 0 ≤ s → s ≤ 255 * i → SRF R p pb 3 n0 m s i := by
  intro k
  induction k with
  | zero =>
    intro i s hk hi0 hi16 hs0 hs1 σ hσ
    have hge : ¬ i < m := by omega
    refine goF 3 rfl rfl rfl ?_
    vnorm FatF_subst
    refine srcR_mop (vs := [b32 i, b32 m]) (c := .bool (decide (i < m))) rfl
      (by rw [b32, b32, constsOf_two, Option.bind_some]; exact cmp_slt32 (by omega) (by omega) hm1 (by omega))
      (inRL_of_noPrim rfl) ?_
    vnorm FatF_subst
    refine srcR_ite_false rfl (by simp [S₂, Const.toBool, Const.ofL1, hge]) (inR_of_noPrim rfl) ?_
    exact jF (y6R R p pb n0 m s i σ hσ) rfl rfl
  | succ k ih =>
    intro i s hk hi0 hi16 hs0 hs1 σ hσ
    have hlt : i < m := by omega
    refine goF 3 rfl rfl rfl ?_
    vnorm FatF_subst
    refine srcR_mop (vs := [b32 i, b32 m]) (c := .bool (decide (i < m))) rfl
      (by rw [b32, b32, constsOf_two, Option.bind_some]; exact cmp_slt32 (by omega) (by omega) hm1 (by omega))
      (inRL_of_noPrim rfl) ?_
    vnorm FatF_subst
    refine srcR_ite_true rfl (by simp [S₂, Const.toBool, Const.ofL1, hlt]) (inR_of_noPrim rfl) ?_
    refine jF (y4R R p pb n0 m s i hs0 (by omega) (fun b => ?_) σ hσ) rfl rfl
    have hb : b.toNat < 256 := b.isLt
    exact y5R R p pb n0 m _ i hi0 (by omega)
      (ih (i + 1) _ (by omega) (by omega) (by omega) (by omega) (by omega))

/-- Block 2: s := 0, i := 0, to the loop. -/
theorem y2R (n0 m : Int) (hm1 : -2147483648 ≤ m) (hm16 : m ≤ 16) (s i : Int) : SRF R p pb 2 n0 m s i := by
  intro σ hσ
  refine goF 2 rfl rfl rfl ?_
  vnorm FatF_subst
  exact jF (y3R R p pb n0 m hm1 hm16 _ 0 0 rfl le_rfl (by omega) le_rfl (by omega) σ hσ) rfl rfl

/-- Block 1 (16 < n): m := 16. -/
theorem y1R (n0 m s i : Int) : SRF R p pb 1 n0 m s i := by
  intro σ hσ
  refine goF 1 rfl rfl rfl ?_
  vnorm FatF_subst
  exact jF (y2R R p pb n0 16 (by omega) le_rfl s i σ hσ) rfl rfl

/-- Block 0: c := 16 < n (n's i32 value); m := n; then block 1 or block 2. -/
theorem y0R (n : Int) (hn1 : -2147483648 ≤ n) (hn2 : n < 2147483648) : SRF R p pb 0 n 0 0 0 := by
  intro σ hσ
  refine goF 0 rfl rfl rfl ?_
  vnorm FatF_subst
  -- row 743: T's poison fill opens block 0: 16 × (the cap-var letE (ret cap), a store of −1), 32 steps
  (vstepRS; try vnorm FatF_subst)
  (vstepRS; try vnorm FatF_subst)
  (vstepRS; try vnorm FatF_subst)
  (vstepRS; try vnorm FatF_subst)
  (vstepRS; try vnorm FatF_subst)
  (vstepRS; try vnorm FatF_subst)
  (vstepRS; try vnorm FatF_subst)
  (vstepRS; try vnorm FatF_subst)
  (vstepRS; try vnorm FatF_subst)
  (vstepRS; try vnorm FatF_subst)
  (vstepRS; try vnorm FatF_subst)
  (vstepRS; try vnorm FatF_subst)
  (vstepRS; try vnorm FatF_subst)
  (vstepRS; try vnorm FatF_subst)
  (vstepRS; try vnorm FatF_subst)
  (vstepRS; try vnorm FatF_subst)
  (vstepRS; try vnorm FatF_subst)
  (vstepRS; try vnorm FatF_subst)
  (vstepRS; try vnorm FatF_subst)
  (vstepRS; try vnorm FatF_subst)
  (vstepRS; try vnorm FatF_subst)
  (vstepRS; try vnorm FatF_subst)
  (vstepRS; try vnorm FatF_subst)
  (vstepRS; try vnorm FatF_subst)
  (vstepRS; try vnorm FatF_subst)
  (vstepRS; try vnorm FatF_subst)
  (vstepRS; try vnorm FatF_subst)
  (vstepRS; try vnorm FatF_subst)
  (vstepRS; try vnorm FatF_subst)
  (vstepRS; try vnorm FatF_subst)
  (vstepRS; try vnorm FatF_subst)
  (vstepRS; try vnorm FatF_subst)
  -- SJ-2b: the run's store is now the 16th store's (bf-548: the jumps named the entry store σ)
  rename_i σf hσf
  refine srcR_mop (vs := [b32 16, b32 n]) (c := .bool (decide (16 < n))) rfl
    (by rw [b32, b32, constsOf_two, Option.bind_some]; exact cmp_slt32 (by omega) (by omega) hn1 hn2) (inRL_of_noPrim rfl) ?_
  vnorm FatF_subst
  by_cases hn : 16 < n
  · refine srcR_ite_true rfl (by simp [S₂, Const.toBool, Const.ofL1, hn]) (inR_of_noPrim rfl) ?_
    exact jF (y1R R p pb n n 0 0 σf hσf) rfl rfl
  · refine srcR_ite_false rfl (by simp [S₂, Const.toBool, Const.ofL1, hn]) (inR_of_noPrim rfl) ?_
    exact jF (y2R R p pb n n hn1 (by omega) 0 0 σf hσf) rfl rfl

end

/-- **sfj_srcInRange.** sum_copy's closed frame-cap instance evaluates in-range atoms at every configuration of its ⟶₂ run, on every
    store and for every n: no region fact, no bound on n and no cell value is assumed. The entry's `ofInt 32` is read as the
    i32 value of n, `(ofInt 32 n).toInt` (`BitVec.ofInt_toInt`). -/
theorem sfj_srcInRange (pb p n : Int) (σ : Store) : SrcInRange (SFJ.eSf' pb p n, σ) := by
  rw [eSf'_eq]
  have hn1 : -2147483648 ≤ (BitVec.ofInt 32 n).toInt := by
    first
    | exact BitVec.le_toInt _
    | (have h := BitVec.le_toInt (BitVec.ofInt 32 n); simp only [Nat.reduceSub, Int.reducePow, Int.reduceNeg] at h; omega)
  have hn2 : (BitVec.ofInt 32 n).toInt < 2147483648 := by
    first
    | exact BitVec.toInt_lt
    | (have h := BitVec.toInt_lt (x := BitVec.ofInt 32 n); simp only [Nat.reduceSub, Int.reducePow] at h; omega)
  refine srcR_mop (vs := [.const (.int n)]) (c := .bits .w32 (BitVec.ofInt 32 (BitVec.ofInt 32 n).toInt)) rfl
    (by rw [BitVec.ofInt_toInt, constsOf_one, Option.bind_some]; exact ofIntW .w32 n) (inRL_of_noPrim rfl) ?_
  vnorm FatF_subst
  exact jF (y0R σ.R p pb _ hn1 hn2 σ rfl) rfl rfl

end Brownfield.SRCSFJ

#print axioms Brownfield.SRCSFJ.setWidth8_32
#print axioms Brownfield.SRCSFJ.zextByte
#print axioms Brownfield.SRCSFJ.y6R
#print axioms Brownfield.SRCSFJ.y5R
#print axioms Brownfield.SRCSFJ.y4R
#print axioms Brownfield.SRCSFJ.y3R
#print axioms Brownfield.SRCSFJ.y0R
#print axioms Brownfield.SRCSFJ.sfj_srcInRange
