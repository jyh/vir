/-
  STATUS-vir row 860 P5d (PREDICTIONS-MUSL-ITEM5-P5D; PRICE-MUSL-ITEM5 (a) P5d): PACKET PART 5 FOR musl, TOTAL. On the domain
  `DNS.dnDom1` (Brownfield/DnSpec1.lean: v1.1.1's walk ends within v1.1.2's bound, and every label it copies keeps
  |out| + b + 1 ≤ min(space, 254)), musl v1.1.1's closed term and v1.1.2's closed term satisfy the SAME total triple from the
  same precondition (`TripleH`: no run faults, every return meets the post, and a return exists): both RETURN S1a's `dnSpec`
  value, leaving dest holding the spec's cells over its old contents and base unchanged.
  Assembled; no new proof of either term. v1.1.1: P5c's `dn1_claim` at fuel `dnBound end`, its END hypothesis from P5b's
  `dnSpec1_dom`, its COPY hypothesis (room = space) from the domain's (room = min(space, 254)) by `fits1_room_mono`.
  v1.1.2: H3's `dn_total`. Off the domain the two versions differ; P5e witnesses each class.
  ASSUMED (B1, T's ONE-REGION rule): end and src are offsets into base's region within its length.
-/
import Brownfield.GreenDn1H2
import Brownfield.DnRel1
import Brownfield.DnTotal

namespace Brownfield.DNV.Item5
open VIRC VIRL1 VIRL2
open Brownfield.TH (TripleH)

/-- Room monotonicity of the COPY clause: a walk whose every copied label fits `room` fits any `room' ≥ room`. -/
theorem fits1_room_mono (msg : List Int) (en cap room room' : Int) (hr : room ≤ room') :
    ∀ (n : Nat) (p : Int) (out : List Int),
      DNS.fits1 msg en cap room n p out = true → DNS.fits1 msg en cap room' n p out = true := by
  intro n
  induction n with
  | zero =>
    intro p out _
    simp [DNS.fits1]
  | succ n ih =>
    intro p out hf
    simp only [DNS.fits1] at hf ⊢
    split_ifs at hf ⊢
    all_goals (try simp only [Bool.and_eq_true, decide_eq_true_eq] at hf ⊢)
    all_goals first
      | rfl
      | exact ih _ _ hf
      | exact ⟨le_trans hf.1 hr, ih _ _ hf.2⟩

/-- v1.1.2's clamped room, min(space, 254), never exceeds space (dest's own cells). -/
theorem room254_le_space (space : Int) : (if space > 254 then 254 else space) ≤ space := by
  split_ifs <;> omega

/-- The domain's COPY clause (room min(space, 254)) gives v1.1.1's own (`One.dnFitsS1`, room = space) at v1.1.2's bound. -/
theorem dnFits1_S1 (msg : List Int) (en src space : Int) (h : DNS.dnFits1 msg en src space = true) :
    One.dnFitsS1 msg en src space (DNS.dnBound en) = true := by
  unfold DNS.dnFits1 at h
  unfold One.dnFitsS1
  by_cases h0 : src = en ∨ msg.getD src.toNat 0 = 0
  · rw [if_pos h0]
  · rw [if_neg h0] at h ⊢
    exact fits1_room_mono msg en _ _ _ (room254_le_space space) _ _ _ h

/-- ROW 860 P5d's CLAIM, packet part 5 for musl: for every base region of bytes holding a message (B1, end ≤ 65,535) and every
  dest region of exactly `space` cells (an i32 ≥ 0), on the domain `dnDom1`, v1.1.1's closed term and v1.1.2's closed term
  satisfy the SAME `TripleH`: neither faults, each RETURNS, and each return is `dnSpec`'s value with dest holding its cells. -/
def DnItem5 : Prop :=
  ∀ (base dest : Int) (Lb Ld : Nat) (fb gd : Int → Int) (en src space : Int),
    B1 Lb en src → SpaceOK Ld space → MsgLen en → Bytes base Lb fb →
    DNS.dnDom1 (msgOf base fb en) en src space →
    TripleH (RegionAt base Lb fb ∗ RegionAt dest Ld gd) (DNR.eD (DNJ.e_v1 en src space) base dest)
        (PostDn base dest Lb Ld fb gd (DNS.dnSpec (msgOf base fb en) en src space)) ∧
      TripleH (RegionAt base Lb fb ∗ RegionAt dest Ld gd) (DNR.eD (DNJ.e_v2 en src space) base dest)
        (PostDn base dest Lb Ld fb gd (DNS.dnSpec (msgOf base fb en) en src space))

theorem dn_item5 : DnItem5 := by
  intro base dest Lb Ld fb gd en src space hB hS hM hby hD
  have hr : DNS.dnSpec1 (msgOf base fb en) en src space (DNS.dnBound en) =
      some (DNS.dnSpec (msgOf base fb en) en src space) :=
    DNS.dnSpec1_dom _ en src space hD
  have hf : One.dnFitsS1 (msgOf base fb en) en src space (DNS.dnBound en) = true :=
    dnFits1_S1 _ en src space hD.2
  exact ⟨One.dn1_claim base dest Lb Ld fb gd en src space (DNS.dnBound en) _ hB hS hM hby hr hf,
    Tot.dn_total base dest Lb Ld fb gd en src space hB hS hM hby⟩

/-! ## The closed witnesses: each theorem at S1b's stores D2 and D4, every hypothesis decided -/

/-- W1 (`dnFits1_S1`, through `fits1_room_mono` and `room254_le_space`): at D4 (census P092) the domain's COPY clause holds,
  with a label copied (1 byte, space 2). -/
example : One.dnFitsS1 (msgOf bBD4 (SRW.byteAt bBD4 msgD4) endD4) endD4 srcD4 spaceD4 (DNS.dnBound endD4) = true :=
  dnFits1_S1 _ _ _ _ (by decide +kernel)

/-- W2 (`dn_item5`) at D2 (census T6, the plain name "a"): both versions' total triples at S1b's store, the domain
  decided by the kernel; the store meets the precondition and is well formed. -/
theorem item5_witness_D2 :
    (TripleH (RegionAt DNW.bBD2 DNW.msgD2.length (SRW.byteAt DNW.bBD2 DNW.msgD2) ∗
        RegionAt DNW.bDD2 DNW.destD2.length (SRW.byteAt DNW.bDD2 DNW.destD2))
      (DNR.eD (DNJ.e_v1 DNW.endD2 DNW.srcD2 DNW.spaceD2) DNW.bBD2 DNW.bDD2)
      (PostDn DNW.bBD2 DNW.bDD2 DNW.msgD2.length DNW.destD2.length (SRW.byteAt DNW.bBD2 DNW.msgD2)
        (SRW.byteAt DNW.bDD2 DNW.destD2)
        (DNS.dnSpec (msgOf DNW.bBD2 (SRW.byteAt DNW.bBD2 DNW.msgD2) DNW.endD2) DNW.endD2 DNW.srcD2 DNW.spaceD2)) ∧
      TripleH (RegionAt DNW.bBD2 DNW.msgD2.length (SRW.byteAt DNW.bBD2 DNW.msgD2) ∗
          RegionAt DNW.bDD2 DNW.destD2.length (SRW.byteAt DNW.bDD2 DNW.destD2))
        (DNR.eD (DNJ.e_v2 DNW.endD2 DNW.srcD2 DNW.spaceD2) DNW.bBD2 DNW.bDD2)
        (PostDn DNW.bBD2 DNW.bDD2 DNW.msgD2.length DNW.destD2.length (SRW.byteAt DNW.bBD2 DNW.msgD2)
          (SRW.byteAt DNW.bDD2 DNW.destD2)
          (DNS.dnSpec (msgOf DNW.bBD2 (SRW.byteAt DNW.bBD2 DNW.msgD2) DNW.endD2) DNW.endD2 DNW.srcD2 DNW.spaceD2))) ∧
    (RegionAt DNW.bBD2 DNW.msgD2.length (SRW.byteAt DNW.bBD2 DNW.msgD2) ∗
        RegionAt DNW.bDD2 DNW.destD2.length (SRW.byteAt DNW.bDD2 DNW.destD2))
      (DNR.wst2 DNW.msgD2 DNW.destD2 DNW.bBD2 DNW.bDD2) ∧
    Store.WF (DNR.wst2 DNW.msgD2 DNW.destD2 DNW.bBD2 DNW.bDD2) :=
  ⟨dn_item5 _ _ _ _ _ _ _ _ _ preD2.2.2.1 preD2.2.2.2.1 preD2.2.2.2.2.1 preD2.2.2.2.2.2
    (by decide +kernel), preD2.1, preD2.2.1⟩

/-- W3 (`dn_item5`) at D4 (census P092: returns a length and writes a cell ≥ 128), as D2. -/
theorem item5_witness_D4 :
    (TripleH (RegionAt bBD4 msgD4.length (SRW.byteAt bBD4 msgD4) ∗ RegionAt bDD4 destD4.length (SRW.byteAt bDD4 destD4))
      (DNR.eD (DNJ.e_v1 endD4 srcD4 spaceD4) bBD4 bDD4)
      (PostDn bBD4 bDD4 msgD4.length destD4.length (SRW.byteAt bBD4 msgD4) (SRW.byteAt bDD4 destD4)
        (DNS.dnSpec (msgOf bBD4 (SRW.byteAt bBD4 msgD4) endD4) endD4 srcD4 spaceD4)) ∧
      TripleH (RegionAt bBD4 msgD4.length (SRW.byteAt bBD4 msgD4) ∗ RegionAt bDD4 destD4.length (SRW.byteAt bDD4 destD4))
        (DNR.eD (DNJ.e_v2 endD4 srcD4 spaceD4) bBD4 bDD4)
        (PostDn bBD4 bDD4 msgD4.length destD4.length (SRW.byteAt bBD4 msgD4) (SRW.byteAt bDD4 destD4)
          (DNS.dnSpec (msgOf bBD4 (SRW.byteAt bBD4 msgD4) endD4) endD4 srcD4 spaceD4))) ∧
    (RegionAt bBD4 msgD4.length (SRW.byteAt bBD4 msgD4) ∗ RegionAt bDD4 destD4.length (SRW.byteAt bDD4 destD4))
      (DNR.wst2 msgD4 destD4 bBD4 bDD4) ∧
    Store.WF (DNR.wst2 msgD4 destD4 bBD4 bDD4) :=
  ⟨dn_item5 _ _ _ _ _ _ _ _ _ preD4.2.2.1 preD4.2.2.2.1 preD4.2.2.2.2.1 preD4.2.2.2.2.2
    (by decide +kernel), preD4.1, preD4.2.1⟩

end Brownfield.DNV.Item5

#print axioms Brownfield.DNV.Item5.fits1_room_mono
#print axioms Brownfield.DNV.Item5.room254_le_space
#print axioms Brownfield.DNV.Item5.dnFits1_S1
#print axioms Brownfield.DNV.Item5.dn_item5
#print axioms Brownfield.DNV.Item5.item5_witness_D2
#print axioms Brownfield.DNV.Item5.item5_witness_D4
