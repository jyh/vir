/-
  STATUS-vir row 880, step L of PRICE-MUSL-M2-VERSIONS-V112 (PREDICTIONS-MUSL-M2-VERSIONS-V112): the agent-written musl fix M2
  against UPSTREAM's fix v1.1.2, ONE post. tools/dn_m2_v112_census.py read the models first: inside BACK2 (along v1.1.2's own
  walk: every pointer it follows points back; the walk ends before v1.1.2's counter runs out; no label is refused by v1.1.2's
  room, clamped to 254, that M2's room, clamped to 256, would accept) M2's spec returns v1.1.2's value and cells on every case
  (0 exceptions over 195,294), and dropping any one clause leaves exceptions. `back2` is that domain along v1.1.2's branches;
  on it M2's spec at v1.1.2's own iteration count is v1.1.2's (`dnSpecM2_of_dnSpec`), and BOTH closed terms meet the SAME post,
  v1.1.2's spec value (`dn_versions_m2_v112`: `dn_total` and `dnM2_claim`). Three counterexamples, decided by the kernel, show
  each clause is needed (census EXTRA X4, a pointer forward; census EXTRA X1, a label and a pointer back to it; `mK`, a name of
  256 cells in space 300). Witnesses at D1, D2 and D4. Hand-written from DnVersionsM2.lean (row 865), v1.1.1 → v1.1.2.
  ASSUMED (B1, T's ONE-REGION rule): end and src are offsets into base's region within its length.
-/
import Mathlib.Tactic.SplitIfs
import Brownfield.DnVersionsM2
import Brownfield.DnTotal

namespace Brownfield.DNS

/-- BACK2 along v1.1.2's own walk for `n` iterations (its counter): every pointer it FOLLOWS points before itself (`j < p`);
  the walk ends before the counter runs out (fuel 0 is `false`); and where v1.1.2 refuses a label (its room `cap`, clamped to
  254), M2 refuses it too (its room `capm`, clamped to 256). -/
def back2 (msg : List Int) (en cap capm : Int) : Nat → Int → List Int → Bool
  | 0, _, _ => false
  | n + 1, p, out =>
    let b := (msg.getD p.toNat 0).toNat
    if b &&& 0xC0 ≠ 0 then
      if p + 1 = en then true
      else
        let j : Int := (((b &&& 0x3F) <<< 8) ||| (msg.getD (p + 1).toNat 0).toNat : Nat)
        if j ≥ en then true else decide (j < p) && back2 msg en cap capm n j out
    else if b ≠ 0 then
      if (b : Int) + 1 ≥ en - p ∨ (b : Int) + 1 > cap - out.length then
        decide ((b : Int) + 1 ≥ en - p ∨ (b : Int) + 1 > capm - out.length)
      else
        let q := p + b + 1
        back2 msg en cap capm n q
          (out ++ (List.range b).map (fun k => msg.getD (p.toNat + 1 + k) 0)
               ++ [if msg.getD q.toNat 0 ≠ 0 then 46 else 0])
    else true

/-- The domain at v1.1.2's entry: true when it returns −1 at once; else `back2` from src, v1.1.2's room clamped to 254, M2's to
  256, for v1.1.2's own (end + 1) / 2 iterations. -/
def dnBack2 (msg : List Int) (en src space : Int) : Bool :=
  if src = en ∨ msg.getD src.toNat 0 = 0 then true
  else back2 msg en (if space > 254 then 254 else space) (if space > 256 then 256 else space) ((en + 1) / 2).toNat src []

/-- On the domain, M2's walk is v1.1.2's: the same branches, the same value, at the same fuel. -/
theorem walkM2_of_walk (msg : List Int) (en src cap capm : Int) (hc : cap ≤ capm) :
    ∀ (n : Nat) (p : Int) (out : List Int) (ln : Int), p < en →
      back2 msg en cap capm n p out = true →
      walkM2 msg en src capm n p out ln = some (walk msg en src cap n p out ln) := by
  intro n
  induction n with
  | zero =>
    intro p out ln _ hb
    simp [back2] at hb
  | succ n ih =>
    intro p out ln hpe hb
    simp only [back2] at hb
    simp only [walk, walkM2]
    split_ifs at hb ⊢
    all_goals first
      | rfl
      | omega
      | (simp only [decide_eq_true_eq] at hb; omega)
      | (simp only [Bool.and_eq_true, decide_eq_true_eq] at hb; omega)
      | (simp only [Bool.and_eq_true, decide_eq_true_eq] at hb; exact ih _ _ _ (by omega) hb.2)
      | exact ih _ _ _ (by omega) hb

/-- **The versions, spec level**: inside the domain, M2's spec at v1.1.2's own iteration count returns v1.1.2's spec value. -/
theorem dnSpecM2_of_dnSpec (msg : List Int) (en src space : Int) (hse : src ≤ en)
    (hb : dnBack2 msg en src space = true) :
    dnSpecM2 msg en src space ((en + 1) / 2).toNat = some (dnSpec msg en src space) := by
  unfold dnBack2 at hb
  unfold dnSpecM2 dnSpec
  by_cases h0 : src = en ∨ msg.getD src.toNat 0 = 0
  · rw [if_pos h0, if_pos h0]
  · rw [if_neg h0] at hb
    rw [if_neg h0, if_neg h0]
    exact walkM2_of_walk msg en src _ _ (by split_ifs <;> omega) _ src [] (-1) (by omega) hb

end Brownfield.DNS

namespace Brownfield.DNV.M2V
open VIRC VIRL1 VIRL2
open Brownfield.TH (TripleH)
open Brownfield.DNV.M2 (e_m2 dnM2_claim mX4)

/-- **ROW 880's VERSIONS THEOREM (M2 against v1.1.2).** For every input meeting the caller's contract (B1, dest of `space`
  cells, end ≤ 65,535, base of bytes) INSIDE BACK2: v1.1.2's closed hardened term and M2's meet the SAME post, v1.1.2's spec
  value with dest holding its cells. v1.1.2's side needs no domain (`dn_total`); M2's is `dnM2_claim` at v1.1.2's iteration
  count, its spec premise from `dnSpecM2_of_dnSpec`. -/
theorem dn_versions_m2_v112 (base dest : Int) (Lb Ld : Nat) (fb gd : Int → Int) (en src space : Int)
    (hB : B1 Lb en src) (hS : SpaceOK Ld space) (hM : MsgLen en) (hby : Bytes base Lb fb)
    (hW : DNS.dnBack2 (msgOf base fb en) en src space = true) :
    TripleH (RegionAt base Lb fb ∗ RegionAt dest Ld gd) (DNR.eD (DNJ.e_v2 en src space) base dest)
      (PostDn base dest Lb Ld fb gd (DNS.dnSpec (msgOf base fb en) en src space)) ∧
    TripleH (RegionAt base Lb fb ∗ RegionAt dest Ld gd) (DNR.eD (e_m2 en src space) base dest)
      (PostDn base dest Lb Ld fb gd (DNS.dnSpec (msgOf base fb en) en src space)) :=
  ⟨Brownfield.DNV.Tot.dn_total base dest Lb Ld fb gd en src space hB hS hM hby,
   dnM2_claim base dest Lb Ld fb gd en src space _ _ hB hS hM hby
     (DNS.dnSpecM2_of_dnSpec _ en src space hB.2.1 hW)⟩

/-! ## Each clause is needed: three counterexamples, every fact decided by the kernel -/

/-- Census EXTRA case X1's message: the label "a", then a pointer BACK to it (a loop). -/
def mX1 : List Int := [1, 97, 192, 0]

/-- A name of 256 cells with no pointer: four labels of 63 bytes, every byte below 192. -/
def mK : List Int := (List.replicate 4 (63 :: List.replicate 63 97)).flatten ++ [0]

/-- FWD (census EXTRA X4, space 10): v1.1.2 returns the name "a" through a pointer FORWARD; the input is outside the domain,
  and M2, at its proved fuel, returns −1 with nothing written. Without the pointer clause the theorem would be false. -/
theorem fwd_outside :
    DNS.dnBack2 mX4 mX4.length 0 10 = false ∧
    DNS.dnSpec mX4 mX4.length 0 10 = (2, [97, 0]) ∧
    DNS.dnSpecM2 mX4 mX4.length 0 10 (DNS.dnBoundM2 0 10) = some (-1, []) := by
  decide +kernel

/-- BOUND (census EXTRA X1, space 10): every pointer points back, but v1.1.2's counter runs out (−1 after 2 cells); M2, at its
  proved fuel, also returns −1, after 10 cells (its room). Without the counter clause the theorem would be false. -/
theorem bound_outside :
    DNS.dnBack2 mX1 mX1.length 0 10 = false ∧
    DNS.dnSpec mX1 mX1.length 0 10 = (-1, [97, 46]) ∧
    (DNS.dnSpecM2 mX1 mX1.length 0 10 (DNS.dnBoundM2 0 10)).map (fun r => (r.1, r.2.length)) = some (-1, 10) := by
  decide +kernel

/-- CLAMP (`mK`, space 300): no pointer; v1.1.2 refuses the fourth label at its room of 254 (−1 after 192 cells); M2 accepts it
  at 256 and returns 257 with 256 cells. Without the clamp clause the theorem would be false. -/
theorem clamp_outside :
    mK.all (fun b => decide (b < 192)) = true ∧
    DNS.dnBack2 mK mK.length 0 300 = false ∧
    (DNS.dnSpec mK mK.length 0 300).1 = -1 ∧ (DNS.dnSpec mK mK.length 0 300).2.length = 192 ∧
    (DNS.dnSpecM2 mK mK.length 0 300 (DNS.dnBoundM2 0 300)).map (fun r => (r.1, r.2.length)) = some (257, 256) := by
  decide +kernel

/-! ## The closed witnesses: one post for v1.1.2 and M2 at D1, D2 and D4 -/

/-- D1 (census T1, where v1.1.1 writes past dest): v1.1.2's and M2's closed terms meet the same post (−1 after 4 cells). -/
theorem dn_versions_v112_D1 :
    TripleH (RegionAt DNW.bBD1 DNW.msgD1.length (SRW.byteAt DNW.bBD1 DNW.msgD1) ∗
        RegionAt DNW.bDD1 DNW.destD1.length (SRW.byteAt DNW.bDD1 DNW.destD1))
      (DNR.eD (DNJ.e_v2 DNW.endD1 DNW.srcD1 DNW.spaceD1) DNW.bBD1 DNW.bDD1)
      (PostDn DNW.bBD1 DNW.bDD1 DNW.msgD1.length DNW.destD1.length (SRW.byteAt DNW.bBD1 DNW.msgD1)
        (SRW.byteAt DNW.bDD1 DNW.destD1)
        (DNS.dnSpec (msgOf DNW.bBD1 (SRW.byteAt DNW.bBD1 DNW.msgD1) DNW.endD1) DNW.endD1 DNW.srcD1 DNW.spaceD1)) ∧
    TripleH (RegionAt DNW.bBD1 DNW.msgD1.length (SRW.byteAt DNW.bBD1 DNW.msgD1) ∗
        RegionAt DNW.bDD1 DNW.destD1.length (SRW.byteAt DNW.bDD1 DNW.destD1))
      (DNR.eD (e_m2 DNW.endD1 DNW.srcD1 DNW.spaceD1) DNW.bBD1 DNW.bDD1)
      (PostDn DNW.bBD1 DNW.bDD1 DNW.msgD1.length DNW.destD1.length (SRW.byteAt DNW.bBD1 DNW.msgD1)
        (SRW.byteAt DNW.bDD1 DNW.destD1)
        (DNS.dnSpec (msgOf DNW.bBD1 (SRW.byteAt DNW.bBD1 DNW.msgD1) DNW.endD1) DNW.endD1 DNW.srcD1 DNW.spaceD1)) :=
  dn_versions_m2_v112 _ _ _ _ _ _ _ _ _ Brownfield.DNV.preD1.2.2.1 Brownfield.DNV.preD1.2.2.2.1
    Brownfield.DNV.preD1.2.2.2.2.1 Brownfield.DNV.preD1.2.2.2.2.2 (by decide +kernel)

/-- D2 (census T6, the name "a"): as D1. -/
theorem dn_versions_v112_D2 :
    TripleH (RegionAt DNW.bBD2 DNW.msgD2.length (SRW.byteAt DNW.bBD2 DNW.msgD2) ∗
        RegionAt DNW.bDD2 DNW.destD2.length (SRW.byteAt DNW.bDD2 DNW.destD2))
      (DNR.eD (DNJ.e_v2 DNW.endD2 DNW.srcD2 DNW.spaceD2) DNW.bBD2 DNW.bDD2)
      (PostDn DNW.bBD2 DNW.bDD2 DNW.msgD2.length DNW.destD2.length (SRW.byteAt DNW.bBD2 DNW.msgD2)
        (SRW.byteAt DNW.bDD2 DNW.destD2)
        (DNS.dnSpec (msgOf DNW.bBD2 (SRW.byteAt DNW.bBD2 DNW.msgD2) DNW.endD2) DNW.endD2 DNW.srcD2 DNW.spaceD2)) ∧
    TripleH (RegionAt DNW.bBD2 DNW.msgD2.length (SRW.byteAt DNW.bBD2 DNW.msgD2) ∗
        RegionAt DNW.bDD2 DNW.destD2.length (SRW.byteAt DNW.bDD2 DNW.destD2))
      (DNR.eD (e_m2 DNW.endD2 DNW.srcD2 DNW.spaceD2) DNW.bBD2 DNW.bDD2)
      (PostDn DNW.bBD2 DNW.bDD2 DNW.msgD2.length DNW.destD2.length (SRW.byteAt DNW.bBD2 DNW.msgD2)
        (SRW.byteAt DNW.bDD2 DNW.destD2)
        (DNS.dnSpec (msgOf DNW.bBD2 (SRW.byteAt DNW.bBD2 DNW.msgD2) DNW.endD2) DNW.endD2 DNW.srcD2 DNW.spaceD2)) :=
  dn_versions_m2_v112 _ _ _ _ _ _ _ _ _ Brownfield.DNV.preD2.2.2.1 Brownfield.DNV.preD2.2.2.2.1
    Brownfield.DNV.preD2.2.2.2.2.1 Brownfield.DNV.preD2.2.2.2.2.2 (by decide +kernel)

/-- D4 (census P092: returns a length and writes a cell ≥ 128): as D1. -/
theorem dn_versions_v112_D4 :
    TripleH (RegionAt bBD4 msgD4.length (SRW.byteAt bBD4 msgD4) ∗ RegionAt bDD4 destD4.length (SRW.byteAt bDD4 destD4))
      (DNR.eD (DNJ.e_v2 endD4 srcD4 spaceD4) bBD4 bDD4)
      (PostDn bBD4 bDD4 msgD4.length destD4.length (SRW.byteAt bBD4 msgD4) (SRW.byteAt bDD4 destD4)
        (DNS.dnSpec (msgOf bBD4 (SRW.byteAt bBD4 msgD4) endD4) endD4 srcD4 spaceD4)) ∧
    TripleH (RegionAt bBD4 msgD4.length (SRW.byteAt bBD4 msgD4) ∗ RegionAt bDD4 destD4.length (SRW.byteAt bDD4 destD4))
      (DNR.eD (e_m2 endD4 srcD4 spaceD4) bBD4 bDD4)
      (PostDn bBD4 bDD4 msgD4.length destD4.length (SRW.byteAt bBD4 msgD4) (SRW.byteAt bDD4 destD4)
        (DNS.dnSpec (msgOf bBD4 (SRW.byteAt bBD4 msgD4) endD4) endD4 srcD4 spaceD4)) :=
  dn_versions_m2_v112 _ _ _ _ _ _ _ _ _ Brownfield.DNV.preD4.2.2.1 Brownfield.DNV.preD4.2.2.2.1
    Brownfield.DNV.preD4.2.2.2.2.1 Brownfield.DNV.preD4.2.2.2.2.2 (by decide +kernel)

end Brownfield.DNV.M2V

#print axioms Brownfield.DNS.walkM2_of_walk
#print axioms Brownfield.DNS.dnSpecM2_of_dnSpec
#print axioms Brownfield.DNV.M2V.dn_versions_m2_v112
#print axioms Brownfield.DNV.M2V.fwd_outside
#print axioms Brownfield.DNV.M2V.bound_outside
#print axioms Brownfield.DNV.M2V.clamp_outside
#print axioms Brownfield.DNV.M2V.dn_versions_v112_D1
#print axioms Brownfield.DNV.M2V.dn_versions_v112_D2
#print axioms Brownfield.DNV.M2V.dn_versions_v112_D4
