/- A MEASUREMENT (tools/mk_srcsf_b4_probe2.py): block 4 kernel cost, bracketed. Not of record. -/
/-
  STATUS-vir row 596 stage 3 (PREDICTIONS-SUMCOPY-SRC SC1–SC3, SC5): sum_copy's frame-cap closed instance `eSf'` evaluates in-range
  atoms at EVERY configuration of its ⟶₂ run (`SrcInRange`), on EVERY store, with no hypothesis. Its only int-valued prims are three
  `add [0, toIntS …]` (in range for every word); the two `addNsw` steps are kept from faulting by the counter alone (i < m ≤ 16, and
  each byte is the `zext` of an 8-bit word whatever the cell held). greenF's skeleton (blocks 0 → 1/2 → 3 → 4 → 5 → 3 … → 6, the loop
  by induction on (m − i).toNat) over SrcR/SrcRS's rules, SrcSv's dispatcher form. Both loads are the FORGETFUL `srcR_ld`.
-/
import Brownfield.S2B.SrcRS
import Brownfield.GreenSumCopyFcv

namespace Brownfield.SRCF
open VIRC VIRL1 VIRL2 Brownfield Brownfield.SR Brownfield.SRS Brownfield.SF

/-- T's dispatcher for sum_copy's frame term is a `chain` of 6 tested blocks and a default (kernel-checked). -/
theorem sf_chain : tl_sum_copy_fcv_body = chain 0 (splitN 64 tl_sum_copy_fcv_body).1 (splitN 64 tl_sum_copy_fcv_body).2 := rfl

/-- The default, block 6: return s (read from the term by a paren-matching script, never typed from memory). -/
def sfRet : Code := .ret (.fst (.snd (.snd (.snd (.var 0)))))
theorem sf_default : (splitN 64 tl_sum_copy_fcv_body).2 = sfRet := rfl

/-- Block k's entry is in range from there on, on every store with region map R. -/
def SRF (R : Finmap (fun _ : Int => Nat)) (p pb : Int) (k : Nat) (n0 m s i : Int) : Prop :=
  ∀ σ : Store, σ.R = R → SrcInRange (.app FatF (stL k n0 m s i p pb), σ)

theorem goF {σ : Store} {a v : Atom₂} {c : Code} (k : Nat) (ha : Atom.eval a = some v)
    (hv : Atom.eval (.fst (Atom.subst v 0 FatF)) = some (.const (.int k)))
    (hb : (splitN 64 tl_sum_copy_fcv_body).1[k]? = some c)
    (h : SrcInRange (((raiseT c).subst 0 v).subst 0 FatF, σ))
    (hI : Atom.InR₂ (Atom.subst v 0 FatF) := by hinr [stL, b32])
    (hA : Atom.InR₂ a := by hinr [stL, b32]) : SrcInRange (.app FatF a, σ) :=
  enterR k sf_chain ha hv hb hI hA h

theorem goRet {σ : Store} {a v : Atom₂} (ha : Atom.eval a = some v)
    (hv : Atom.eval (.fst (Atom.subst v 0 FatF)) = some (.const (.int 6)))
    (h : SrcInRange (((raiseT sfRet).subst 0 v).subst 0 FatF, σ))
    (hI : Atom.InR₂ (Atom.subst v 0 FatF) := by hinr [stL, b32])
    (hA : Atom.InR₂ a := by hinr [stL, b32]) : SrcInRange (.app FatF a, σ) := by
  rw [← sf_default] at h
  exact enter_defaultR 6 sf_chain ha hv rfl hI hA h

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

/-- `add nsw i32` of a running sum s ≤ 3825 and ANY zero-extended byte: no fault. -/
theorem addNswByte {a : Int} (b : BitVec 8) (ha1 : 0 ≤ a) (ha2 : a ≤ 3825) :
    (MOp.chk .addNsw .w32).apply [.bits .w32 (BitVec.ofInt 32 a), .bits .w32 (b.setWidth 32)]
      = some (.bits .w32 (BitVec.ofInt 32 (a + (b.toNat : Int)))) := by
  have hb : b.toNat < 256 := b.isLt
  rw [setWidth8_32]
  exact addNsw32 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

/-- `zext i8 → i32` of ANY byte, in TLOps' `ofInt 32` form (greenF's zext8_32 for a symbolic byte). -/
theorem zextByte (b : BitVec 8) :
    (MOp.zext .p8_32).apply [.bits .w8 b] = some (.bits .w32 (BitVec.ofInt 32 (b.toNat : Int))) := by
  show some (Const.bits .w32 (b.setWidth 32)) = _
  rw [setWidth8_32]

section
variable (R : Finmap (fun _ : Int => Nat)) (p pb : Int)

set_option maxHeartbeats 100000 in
theorem b16x100k (n0 m s i : Int) (hs0 : 0 ≤ s) (hs1 : s ≤ 3825) : SRF R p pb 4 n0 m s i := by
  intro σ hσ
  refine goF 4 rfl rfl rfl ?_
  vnorm FatF_subst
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
  all_goals sorry

set_option maxHeartbeats 400000 in
theorem b17x400k (n0 m s i : Int) (hs0 : 0 ≤ s) (hs1 : s ≤ 3825) : SRF R p pb 4 n0 m s i := by
  intro σ hσ
  refine goF 4 rfl rfl rfl ?_
  vrunRS FatF_subst
  rename_i n1 σ' hσ' n2
  refine srcR_mop (c := .bits .w32 (BitVec.ofInt 32 (s + ((BitVec.ofInt 8 n2).toNat : Int)))) rfl ?_ (inRL_of_noPrim rfl) ?_
  · simp only [constsOf_two, Option.bind_some]
    exact addNswByte (BitVec.ofInt 8 n2) hs0 hs1
  all_goals sorry

set_option maxHeartbeats 2000000 in
theorem b17x2M (n0 m s i : Int) (hs0 : 0 ≤ s) (hs1 : s ≤ 3825) : SRF R p pb 4 n0 m s i := by
  intro σ hσ
  refine goF 4 rfl rfl rfl ?_
  vrunRS FatF_subst
  rename_i n1 σ' hσ' n2
  refine srcR_mop (c := .bits .w32 (BitVec.ofInt 32 (s + ((BitVec.ofInt 8 n2).toNat : Int)))) rfl ?_ (inRL_of_noPrim rfl) ?_
  · simp only [constsOf_two, Option.bind_some]
    exact addNswByte (BitVec.ofInt 8 n2) hs0 hs1
  all_goals sorry

set_option maxHeartbeats 20000000 in
theorem b17x20M (n0 m s i : Int) (hs0 : 0 ≤ s) (hs1 : s ≤ 3825) : SRF R p pb 4 n0 m s i := by
  intro σ hσ
  refine goF 4 rfl rfl rfl ?_
  vrunRS FatF_subst
  rename_i n1 σ' hσ' n2
  refine srcR_mop (c := .bits .w32 (BitVec.ofInt 32 (s + ((BitVec.ofInt 8 n2).toNat : Int)))) rfl ?_ (inRL_of_noPrim rfl) ?_
  · simp only [constsOf_two, Option.bind_some]
    exact addNswByte (BitVec.ofInt 8 n2) hs0 hs1
  all_goals sorry

theorem e17 (n0 m s i : Int) (hs0 : 0 ≤ s) (hs1 : s ≤ 3825) : SRF R p pb 4 n0 m s i := by
  intro σ hσ
  refine goF 4 rfl rfl rfl ?_
  vnorm FatF_subst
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
  all_goals sorry

end

end Brownfield.SRCF
