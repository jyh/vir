/-
  STATUS-vir row 865, route step 4 of DESIGN-MUSL-AGENT-FIX (PREDICTIONS-MUSL-M2-VERSIONS): M2 against v1.1.1, ONE post.
  Check W (logs/cand861-musl-model-checks.out) read the model: where v1.1.1 returns having followed only backward pointers, M2
  returns the same value and bytes. As a theorem the domain needs a second clause, read while pinning row 865's step 3: every
  label v1.1.1 copies fits the CLAMPED room (min(space, 256)), not merely dest's own cells. `back1` is that domain along
  v1.1.1's own branches (fits1's text plus the pointer clause, its room the clamp). On it M2's spec equals v1.1.1's
  (`dnSpecM2_of_dnSpec1`), and BOTH closed terms meet the SAME post (`dn_versions_m2`). Two counterexamples, decided by the
  kernel, show each clause is needed: census EXTRA X4 (a pointer forward, every copy inside dest) and `mC` (a 265-byte name,
  no pointer, inside dest's 300 cells but past the clamp). Witnesses at D2 and D4, where v1.1.1, v1.1.2's spec and M2 meet
  one post; D1 and D3 are outside the domain. Hand-written; probe: tools/dn_m2_versions_probe.py.
  ASSUMED (B1, T's ONE-REGION rule): end and src are offsets into base's region within its length.
-/
import Mathlib.Tactic.SplitIfs
import Brownfield.GreenDnM2H2
import Brownfield.GreenDn1H2

namespace Brownfield.DNS

/-- Check W's domain along walk1's own branches for `n` iterations: every pointer walk1 FOLLOWS points before itself
  (`j < p`), and every label it copies keeps |out| + b + 1 ≤ cap, the CLAMPED room. fits1's text with room := cap, plus the
  pointer clause. -/
def back1 (msg : List Int) (en cap : Int) : Nat → Int → List Int → Bool
  | 0, _, _ => true
  | n + 1, p, out =>
    let b := (msg.getD p.toNat 0).toNat
    if b &&& 0xC0 ≠ 0 then
      if p + 1 = en then true
      else
        let j : Int := (((b &&& 0x3F) <<< 8) ||| (msg.getD (p + 1).toNat 0).toNat : Nat)
        if j ≥ en then true else decide (j < p) && back1 msg en cap n j out
    else if b ≠ 0 then
      if (b : Int) + 1 ≥ en - p ∨ (b : Int) + 1 > cap then true
      else
        let q := p + b + 1
        decide ((out.length : Int) + b + 1 ≤ cap) &&
          back1 msg en cap n q
            (out ++ (List.range b).map (fun k => msg.getD (p.toNat + 1 + k) 0)
                 ++ [if msg.getD q.toNat 0 ≠ 0 then 46 else 0])
    else true

/-- The domain at v1.1.1's entry: true when it returns −1 at once; else `back1` from src with space clamped to 256. -/
def dnBack1 (msg : List Int) (en src space : Int) (n : Nat) : Bool :=
  if src = en ∨ msg.getD src.toNat 0 = 0 then true
  else back1 msg en (if space > 256 then 256 else space) n src []

/-- On the domain, M2's walk is v1.1.1's: the same branches, the same value, at the same fuel. -/
theorem walkM2_of_walk1 (msg : List Int) (en src cap : Int) :
    ∀ (n : Nat) (p : Int) (out : List Int) (ln : Int) (r : Int × List Int), p < en →
      walk1 msg en src cap n p out ln = some r → back1 msg en cap n p out = true →
      walkM2 msg en src cap n p out ln = some r := by
  intro n
  induction n with
  | zero =>
    intro p out ln r _ h _
    simp [walk1] at h
  | succ n ih =>
    intro p out ln r hpe h hb
    simp only [walk1] at h
    simp only [back1] at hb
    simp only [walkM2]
    split_ifs at h hb ⊢
    all_goals first
      | exact h
      | omega
      | (simp only [Bool.and_eq_true, decide_eq_true_eq] at hb; omega)
      | (simp only [Bool.and_eq_true, decide_eq_true_eq] at hb; exact ih _ _ _ _ (by omega) h hb.2)

/-- **The versions, spec level**: where v1.1.1's spec returns r inside the domain, M2's returns r. -/
theorem dnSpecM2_of_dnSpec1 (msg : List Int) (en src space : Int) (n : Nat) (r : Int × List Int) (hse : src ≤ en)
    (h : dnSpec1 msg en src space n = some r) (hb : dnBack1 msg en src space n = true) :
    dnSpecM2 msg en src space n = some r := by
  unfold dnSpec1 at h
  unfold dnBack1 at hb
  unfold dnSpecM2
  by_cases h0 : src = en ∨ msg.getD src.toNat 0 = 0
  · rw [if_pos h0] at h ⊢
    exact h
  · rw [if_neg h0] at h hb ⊢
    exact walkM2_of_walk1 msg en src _ n src [] (-1) r (by omega) h hb

/-- The domain's copy clause implies v1.1.1's own (`fits1` against any room at least the clamp). -/
theorem fits1_of_back1 (msg : List Int) (en cap room : Int) (hr : cap ≤ room) :
    ∀ (n : Nat) (p : Int) (out : List Int), back1 msg en cap n p out = true → fits1 msg en cap room n p out = true := by
  intro n
  induction n with
  | zero =>
    intro p out _
    simp [fits1]
  | succ n ih =>
    intro p out hb
    simp only [back1] at hb
    simp only [fits1]
    split_ifs at hb ⊢
    all_goals first
      | rfl
      | (simp only [Bool.and_eq_true, decide_eq_true_eq] at hb; exact ih _ _ hb.2)
      | (simp only [Bool.and_eq_true, decide_eq_true_eq] at hb ⊢; exact ⟨by omega, ih _ _ hb.2⟩)

end Brownfield.DNS

namespace Brownfield.DNV.M2
open VIRC VIRL1 VIRL2
open Brownfield.TH (TripleH)

/-- The domain implies v1.1.1's COPY hypothesis of row 860 P5c (room = dest's cells, at least the clamp). -/
theorem dnFitsS1_of_dnBack1 (msg : List Int) (en src space : Int) (n : Nat)
    (hb : DNS.dnBack1 msg en src space n = true) : One.dnFitsS1 msg en src space n = true := by
  unfold DNS.dnBack1 at hb
  unfold One.dnFitsS1
  by_cases h0 : src = en ∨ msg.getD src.toNat 0 = 0
  · rw [if_pos h0]
  · rw [if_neg h0] at hb ⊢
    exact DNS.fits1_of_back1 msg en _ space (by split_ifs <;> omega) n src [] hb

/-- **ROW 865's VERSIONS THEOREM (route step 4).** For every input meeting the caller's contract (B1, dest of `space` cells,
  end ≤ 65,535, base of bytes) at which v1.1.1's spec returns r within n iterations INSIDE check W's domain (every pointer it
  follows points back; every label it copies fits the clamped room): v1.1.1's closed hardened term and M2's meet the SAME post,
  r's value with dest holding r's cells. -/
theorem dn_versions_m2 (base dest : Int) (Lb Ld : Nat) (fb gd : Int → Int) (en src space : Int) (n : Nat)
    (r : Int × List Int) (hB : B1 Lb en src) (hS : SpaceOK Ld space) (hM : MsgLen en) (hby : Bytes base Lb fb)
    (h1 : DNS.dnSpec1 (msgOf base fb en) en src space n = some r)
    (hW : DNS.dnBack1 (msgOf base fb en) en src space n = true) :
    TripleH (RegionAt base Lb fb ∗ RegionAt dest Ld gd) (DNR.eD (DNJ.e_v1 en src space) base dest)
      (PostDn base dest Lb Ld fb gd r) ∧
    TripleH (RegionAt base Lb fb ∗ RegionAt dest Ld gd) (DNR.eD (e_m2 en src space) base dest)
      (PostDn base dest Lb Ld fb gd r) :=
  ⟨One.dn1_claim base dest Lb Ld fb gd en src space n r hB hS hM hby h1 (dnFitsS1_of_dnBack1 _ en src space n hW),
   dnM2_claim base dest Lb Ld fb gd en src space n r hB hS hM hby
     (DNS.dnSpecM2_of_dnSpec1 _ en src space n r hB.2.1 h1 hW)⟩

/-! ## Each clause is needed: two counterexamples, every fact decided by the kernel -/

/-- Census EXTRA case X4's message: a pointer FORWARD (to offset 2) to the name "a". -/
def mX4 : List Int := [192, 2, 1, 97, 0]

/-- A 265-byte name with no pointer: four labels of 63 bytes and one of 8, every byte below 192. -/
def mC : List Int := (List.replicate 4 (63 :: List.replicate 63 97)).flatten ++ (8 :: List.replicate 8 97) ++ [0]

/-- X4, space 10: v1.1.1 returns and every copy fits dest (its own COPY clause), but its pointer points forward, so the input
  is outside the domain, and M2's value differs. Without the pointer clause the versions theorem would be false. -/
theorem x4_outside :
    (DNS.dnSpec1 mX4 mX4.length 0 10 (DNS.dnBoundM2 0 10)).isSome = true ∧
    One.dnFitsS1 mX4 mX4.length 0 10 (DNS.dnBoundM2 0 10) = true ∧
    DNS.dnBack1 mX4 mX4.length 0 10 (DNS.dnBoundM2 0 10) = false ∧
    decide (DNS.dnSpecM2 mX4 mX4.length 0 10 (DNS.dnBoundM2 0 10) =
      DNS.dnSpec1 mX4 mX4.length 0 10 (DNS.dnBoundM2 0 10)) = false := by
  decide +kernel

/-- mC, space 300: no pointer at all, v1.1.1 returns and every copy fits dest's 300 cells, but the name passes the clamp (256),
  so the input is outside the domain, and M2's value differs. Without the clamp clause the theorem would be false. -/
theorem c_outside :
    mC.all (fun b => decide (b < 192)) = true ∧
    (DNS.dnSpec1 mC mC.length 0 300 (DNS.dnBoundM2 0 300)).isSome = true ∧
    One.dnFitsS1 mC mC.length 0 300 (DNS.dnBoundM2 0 300) = true ∧
    DNS.dnBack1 mC mC.length 0 300 (DNS.dnBoundM2 0 300) = false ∧
    decide (DNS.dnSpecM2 mC mC.length 0 300 (DNS.dnBoundM2 0 300) =
      DNS.dnSpec1 mC mC.length 0 300 (DNS.dnBoundM2 0 300)) = false := by
  decide +kernel

/-- c_outside's domain fact by itself (the red controls rewrite with it). -/
theorem c_back : DNS.dnBack1 mC mC.length 0 300 (DNS.dnBoundM2 0 300) = false := c_outside.2.2.2.1

/-- D1 (census T1, where v1.1.1 writes past dest) and D3 (census T2, a pointer to itself, where v1.1.1 hangs) are outside
  the domain, at walkM2_ends' fuel. -/
theorem d1_d3_outside :
    DNS.dnBack1 (msgOf DNW.bBD1 (SRW.byteAt DNW.bBD1 DNW.msgD1) DNW.endD1) DNW.endD1 DNW.srcD1 DNW.spaceD1
      (DNS.dnBoundM2 DNW.srcD1 DNW.spaceD1) = false ∧
    DNS.dnBack1 (msgOf DNW.bBD3 (SRW.byteAt DNW.bBD3 DNW.msgD3) DNW.endD3) DNW.endD3 DNW.srcD3 DNW.spaceD3
      (DNS.dnBoundM2 DNW.srcD3 DNW.spaceD3) = false := by
  decide +kernel

/-! ## The closed witnesses: one post for v1.1.1 and M2 at D2 and D4 (r is v1.1.2's spec value there, as row 860's) -/

/-- D2 (census T6, the name "a"): v1.1.1's and M2's closed terms meet the same post, v1.1.2's spec value. -/
theorem dn_versions_D2 :
    TripleH (RegionAt DNW.bBD2 DNW.msgD2.length (SRW.byteAt DNW.bBD2 DNW.msgD2) ∗
        RegionAt DNW.bDD2 DNW.destD2.length (SRW.byteAt DNW.bDD2 DNW.destD2))
      (DNR.eD (DNJ.e_v1 DNW.endD2 DNW.srcD2 DNW.spaceD2) DNW.bBD2 DNW.bDD2)
      (PostDn DNW.bBD2 DNW.bDD2 DNW.msgD2.length DNW.destD2.length (SRW.byteAt DNW.bBD2 DNW.msgD2)
        (SRW.byteAt DNW.bDD2 DNW.destD2)
        (DNS.dnSpec (msgOf DNW.bBD2 (SRW.byteAt DNW.bBD2 DNW.msgD2) DNW.endD2) DNW.endD2 DNW.srcD2 DNW.spaceD2)) ∧
    TripleH (RegionAt DNW.bBD2 DNW.msgD2.length (SRW.byteAt DNW.bBD2 DNW.msgD2) ∗
        RegionAt DNW.bDD2 DNW.destD2.length (SRW.byteAt DNW.bDD2 DNW.destD2))
      (DNR.eD (e_m2 DNW.endD2 DNW.srcD2 DNW.spaceD2) DNW.bBD2 DNW.bDD2)
      (PostDn DNW.bBD2 DNW.bDD2 DNW.msgD2.length DNW.destD2.length (SRW.byteAt DNW.bBD2 DNW.msgD2)
        (SRW.byteAt DNW.bDD2 DNW.destD2)
        (DNS.dnSpec (msgOf DNW.bBD2 (SRW.byteAt DNW.bBD2 DNW.msgD2) DNW.endD2) DNW.endD2 DNW.srcD2 DNW.spaceD2)) :=
  dn_versions_m2 _ _ _ _ _ _ _ _ _ (DNS.dnBound DNW.endD2) _ preD2.2.2.1 preD2.2.2.2.1 preD2.2.2.2.2.1 preD2.2.2.2.2.2
    (by decide +kernel) (by decide +kernel)

/-- D4 (census P092: returns a length and writes a cell ≥ 128): as D2. -/
theorem dn_versions_D4 :
    TripleH (RegionAt bBD4 msgD4.length (SRW.byteAt bBD4 msgD4) ∗ RegionAt bDD4 destD4.length (SRW.byteAt bDD4 destD4))
      (DNR.eD (DNJ.e_v1 endD4 srcD4 spaceD4) bBD4 bDD4)
      (PostDn bBD4 bDD4 msgD4.length destD4.length (SRW.byteAt bBD4 msgD4) (SRW.byteAt bDD4 destD4)
        (DNS.dnSpec (msgOf bBD4 (SRW.byteAt bBD4 msgD4) endD4) endD4 srcD4 spaceD4)) ∧
    TripleH (RegionAt bBD4 msgD4.length (SRW.byteAt bBD4 msgD4) ∗ RegionAt bDD4 destD4.length (SRW.byteAt bDD4 destD4))
      (DNR.eD (e_m2 endD4 srcD4 spaceD4) bBD4 bDD4)
      (PostDn bBD4 bDD4 msgD4.length destD4.length (SRW.byteAt bBD4 msgD4) (SRW.byteAt bDD4 destD4)
        (DNS.dnSpec (msgOf bBD4 (SRW.byteAt bBD4 msgD4) endD4) endD4 srcD4 spaceD4)) :=
  dn_versions_m2 _ _ _ _ _ _ _ _ _ (DNS.dnBound endD4) _ preD4.2.2.1 preD4.2.2.2.1 preD4.2.2.2.2.1 preD4.2.2.2.2.2
    (by decide +kernel) (by decide +kernel)

end Brownfield.DNV.M2

#print axioms Brownfield.DNS.walkM2_of_walk1
#print axioms Brownfield.DNS.dnSpecM2_of_dnSpec1
#print axioms Brownfield.DNS.fits1_of_back1
#print axioms Brownfield.DNV.M2.dnFitsS1_of_dnBack1
#print axioms Brownfield.DNV.M2.dn_versions_m2
#print axioms Brownfield.DNV.M2.x4_outside
#print axioms Brownfield.DNV.M2.c_outside
#print axioms Brownfield.DNV.M2.d1_d3_outside
#print axioms Brownfield.DNV.M2.dn_versions_D2
#print axioms Brownfield.DNV.M2.dn_versions_D4
