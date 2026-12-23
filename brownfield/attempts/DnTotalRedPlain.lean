/-
  STATUS-vir row 862 H3 (PREDICTIONS-TRIPLEH-H3; PRICE-MUSL-ITEM5 (b) H3): `dn_total`, musl v1.1.2's __dn_expand claim with the
  TOTAL triple written out: under B1, SpaceOK, MsgLen and Bytes, every ⟶₂ run of the closed term from the two regions (any
  disjoint frame) REACHES a `ret`, and it returns S1a's `dnSpec` value with dest holding the spec's cells. Proved by H2's
  regenerated `Brownfield.DNV.Tot.dn_claim : DnClaimH`; nothing here is a new proof of the claim.
  At D3 (census T2: the message `C0 00`, a compression pointer to itself), the HANG'S PAIR ON ONE SEMANTICS: v1.1.1's ⟶₂ run
  never stops (`Brownfield.DNH.v1_diverges_D3`, DivergeDnExpand.lean:70: every reached configuration has a step), and v1.1.2's
  run from the same store is not of that form (`TH.halts_not_diverges` on `dn_total`), it REACHES a `ret`, and the value is
  dnSpec's, which is −1 there. DNH's `v2_returns_D3` reached the same `ret` by a kernel run of the IR (4000 steps); here it
  comes from the general theorem, with no run. The frame is the empty store.
  ASSUMED (B1, T's ONE-REGION rule): end and src are offsets into base's region within its length.
-/
import Brownfield.GreenDnJH4
import Brownfield.S2B.StoreUnion

namespace Brownfield.DNV.Tot
open VIRC VIRL1 VIRL2
open Brownfield.TH (TripleH halts_not_diverges)

/-- **dn_total** (row 862 H3): DnClaim with `TripleH`. From base holding a message of bytes (B1, end ≤ 65,535) and dest a region
  of `space` cells, every ⟶₂ run of musl v1.1.2's closed term (any disjoint frame) reaches a `ret`; it never faults; it returns
  S1a's spec value and leaves dest holding the spec's cells over its old contents, base unchanged. -/
theorem dn_total :
    ∀ (base dest : Int) (Lb Ld : Nat) (fb gd : Int → Int) (en src space : Int),
      B1 Lb en src → SpaceOK Ld space → MsgLen en → Bytes base Lb fb →
      TripleH (RegionAt base Lb fb ∗ RegionAt dest Ld gd) (DNR.eD (DNJ.e_v2 en src space) base dest)
        (PostDn base dest Lb Ld fb gd (DNS.dnSpec (msgOf base fb en) en src space)) :=
  Brownfield.DNV.dn_claim

/-- `dn_total` at D3's store (DNH's: base holds `C0 00`, dest 10 cells), its hypotheses from `Brownfield.DNV.preD3`. -/
theorem dn_total_D3 :
    TripleH (RegionAt DNW.bBD3 DNW.msgD3.length (SRW.byteAt DNW.bBD3 DNW.msgD3) ∗
        RegionAt DNW.bDD3 DNW.destD3.length (SRW.byteAt DNW.bDD3 DNW.destD3))
      (DNR.eD (DNJ.e_v2 DNW.endD3 DNW.srcD3 DNW.spaceD3) DNW.bBD3 DNW.bDD3)
      (PostDn DNW.bBD3 DNW.bDD3 DNW.msgD3.length DNW.destD3.length (SRW.byteAt DNW.bBD3 DNW.msgD3)
        (SRW.byteAt DNW.bDD3 DNW.destD3)
        (DNS.dnSpec (msgOf DNW.bBD3 (SRW.byteAt DNW.bBD3 DNW.msgD3) DNW.endD3) DNW.endD3 DNW.srcD3 DNW.spaceD3)) :=
  dn_total _ _ _ _ _ _ _ _ _ Brownfield.DNV.preD3.2.2.1 Brownfield.DNV.preD3.2.2.2.1 Brownfield.DNV.preD3.2.2.2.2.1
    Brownfield.DNV.preD3.2.2.2.2.2

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
/-- The spec's value at D3: −1 (the pointer to itself exhausts v1.1.2's counter). -/
theorem specD3 :
    (DNS.dnSpec (msgOf DNW.bBD3 (SRW.byteAt DNW.bBD3 DNW.msgD3) DNW.endD3) DNW.endD3 DNW.srcD3 DNW.spaceD3).1 = -1 := by
  decide +kernel

/-- **v1.1.2 RETURNS −1 at D3, from `dn_total`:** the ⟶₂ run from DNH's store reaches a `ret` whose atom evaluates to the i32
  −1. No run of the term is computed: the halting clause gives the `ret`, the triple's post gives its value. -/
theorem v2_returns_D3_total :
    ∃ a σ', Steps₂ (DNR.eD (DNJ.e_v2 DNW.endD3 DNW.srcD3 DNW.spaceD3) DNW.bBD3 DNW.bDD3,
        DNR.wst2 DNW.msgD3 DNW.destD3 DNW.bBD3 DNW.bDD3) (.ret a, σ') ∧
      a.eval = some (.const (.bits .w32 (BitVec.ofInt 32 (-1)))) := by
  have hwf : Store.WF (DNR.wst2 DNW.msgD3 DNW.destD3 DNW.bBD3 DNW.bDD3 ⊎ Store.empty) := by
    rw [STU.union_empty]; exact Brownfield.DNV.preD3.2.1
  obtain ⟨a, σ', hs⟩ := dn_total_D3.2 _ Store.empty Brownfield.DNV.preD3.1 (STU.disj_empty _) hwf
  obtain ⟨v, σq, hv, -, -, -, hQ⟩ :=
    (dn_total_D3.1 _ Store.empty Brownfield.DNV.preD3.1 (STU.disj_empty _) hwf).2 a σ' hs
  obtain ⟨hv1, -⟩ := hQ
  rw [STU.union_empty] at hs
  refine ⟨a, σ', hs, ?_⟩
  rw [hv, hv1, specD3]

/-- **The hang's pair on one semantics (D3, DNH's store, the ⟶₂ relation of L2):** v1.1.1's run never stops (every reached
  configuration has a step: `Brownfield.DNH.v1_diverges_D3`), and v1.1.2's run is NOT of that form (`halts_not_diverges` on
  `dn_total_D3`, the empty frame). -/
theorem hang_pair_D3 :
    (∀ S, Steps₂ (DNR.eD (DNJ.e_v1 DNW.endD3 DNW.srcD3 DNW.spaceD3) DNW.bBD3 DNW.bDD3,
        DNR.wst2 DNW.msgD3 DNW.destD3 DNW.bBD3 DNW.bDD3) S → ∃ S', Step₂ S S') ∧
    ¬ (∀ S, Steps₂ (DNR.eD (DNJ.e_v2 DNW.endD3 DNW.srcD3 DNW.spaceD3) DNW.bBD3 DNW.bDD3,
        DNR.wst2 DNW.msgD3 DNW.destD3 DNW.bBD3 DNW.bDD3) S → ∃ S', Step₂ S S') := by
  refine ⟨Brownfield.DNH.v1_diverges_D3.2.2, ?_⟩
  have h := halts_not_diverges dn_total_D3 (σf := Store.empty) Brownfield.DNV.preD3.1 (STU.disj_empty _)
    (by rw [STU.union_empty]; exact Brownfield.DNV.preD3.2.1)
  rwa [STU.union_empty] at h

end Brownfield.DNV.Tot

#print axioms Brownfield.DNV.Tot.dn_total
#print axioms Brownfield.DNV.Tot.dn_total_D3
#print axioms Brownfield.DNV.Tot.specD3
#print axioms Brownfield.DNV.Tot.v2_returns_D3_total
#print axioms Brownfield.DNV.Tot.hang_pair_D3
