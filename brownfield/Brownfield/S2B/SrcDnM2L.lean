/-
  STATUS-vir row 874 stage S3b (PREDICTIONS-DN-M2-X86-S3B; HAND-WRITTEN over the generated block lemmas of S2B/SrcDnM2.lean):
  the two loops of the agent-written musl fix M2's hardened term and the assembly from block 0, all at stage 3 (`SrcInRange`).
  - `d19L`, the copy loop (b19 ⇄ b20), by strong induction on (Ld − dest.addr).toNat (v1.1.2's d21L) with ONE change: its exit,
    b21, is a hypothesis at every j and p and at every dest.addr ≥ da₀, the dest.addr at which the loop was entered;
  - `d6L`, the outer loop (musl's `for (;;)`, b6 … b26, NO counter), by strong induction on the lexicographic (Ld − dest.addr,
    p) as ONE Nat, `(Ld − da).toNat · 2^62 + (p + 2^60).toNat` (PRICE-MUSL-M2-X86-S3): the POINTER path (b13) returns to b6 at
    p' = 0 + toIntS (sext j) = j.toInt < p (d11R's decided compare hands ¬ p ≤ j.toInt), dest.addr unchanged; the LABEL path
    (the copy loop's exit b21, then b25) at dest.addr' + 1 with dest.addr' ≥ dest.addr, whatever p' is;
  - `dnM2_srcR`: block 0's entry is in range at EVERY state, on every store with region map R, given base's and dest's
    lookups, Lb, Ld ≤ 2^60 and 0 ≤ src ≤ end ≤ 65,535 (B1, MsgLen).
  ASSUMED (B1, T's ONE-REGION rule): end and src are offsets into base's region within its length.
-/
import Brownfield.S2B.SrcDnM2

namespace Brownfield.SRCDNM2
open VIRC VIRL1 VIRL2 Brownfield Brownfield.SR Brownfield.SRS Brownfield.SRN

/-- sxBP's term is j.toInt: `DNV.sxI` at the stage-3 stepper's spelling, implicits included (by defeq, as `sxBP` is `sxB`).
  Stated OUTSIDE the section (v1.1.2's ADDENDUM 3: inside it, `include` gives it the section variables). -/
theorem sxBP_eq (x : BitVec 32) :
    @BitVec.toInt Width.w64.n (@BitVec.signExtend WPair.p32_64.lo.n WPair.p32_64.hi.n x) = x.toInt := DNV.sxI x

section
variable (R : Finmap (fun _ : Int => Nat)) (base dest s_end s_src : Int) (Lb Ld : Nat)
    (hB : R.lookup base = some Lb) (hD : R.lookup dest = some Ld) (hLb : Lb ≤ 2 ^ 60) (hLd : Ld ≤ 2 ^ 60)
    (hE0 : 0 ≤ s_end) (hE1 : s_end ≤ 65535) (hS0 : 0 ≤ s_src) (hS1 : s_src ≤ s_end)
include hB hD hLb hLd hE0 hE1 hS0 hS1

/-- The copy loop at block 19, by strong induction on (Ld − dest.addr).toNat; its exit, block 21, is H21 at every j and p and
  at every dest.addr ≥ da₀. -/
theorem d19L (s_space s_retval s_space_addr s_len : BitVec 32) (da₀ : Int)
    (H21 : ∀ (y : BitVec 32) (p da : Int), da₀ ≤ da → RP R base dest s_end s_src Ld 21 s_space s_retval s_space_addr s_len y
      s_end s_src p da) :
    ∀ (k : Nat) (j : BitVec 32) (p da : Int), k = ((Ld : Int) - da).toNat → da₀ ≤ da →
      RP R base dest s_end s_src Ld 19 s_space s_retval s_space_addr s_len j s_end s_src p da := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro j p da hk hda
    exact d19R R base dest s_end s_src Lb Ld hB hD hLb hLd hE0 hE1 hS0 hS1 s_space s_retval s_space_addr s_len j p da
      (fun y => d20R R base dest s_end s_src Lb Ld hB hD hLb hLd hE0 hE1 hS0 hS1 s_space s_retval s_space_addr s_len y p da
        (fun hp0 hpL ha0 haL => ih _ (by omega) y (p + 1) (da + 1) rfl (by omega) hp0 hpL ha0 haL))
      (fun y => H21 y p da hda)

/-- The outer loop at block 6 (no counter), by strong induction on the lexicographic (Ld − dest.addr, p) as one Nat, at every
  slot. -/
theorem d6L : ∀ (k : Nat) (s_space s_retval s_space_addr s_len s_j : BitVec 32) (p da : Int),
    k = ((Ld : Int) - da).toNat * 4611686018427387904 + (p + 1152921504606846976).toNat →
      RD R base dest s_end s_src Ld 6 s_space s_retval s_space_addr s_len s_j s_end s_src p da := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro s_space s_retval s_space_addr s_len s_j p da hk
    -- b26 at (p', da') whose measure is below k, under the region the jump into b6 discharges: back to the loop head
    have H26 : ∀ (s_space_addr s_len s_j : BitVec 32) (p' da' : Int),
        (-1152921504606846976 ≤ p' → p' ≤ 1152921504606846976 → 0 ≤ da' → da' ≤ (Ld : Int) →
          ((Ld : Int) - da').toNat * 4611686018427387904 + (p' + 1152921504606846976).toNat < k) →
        RD R base dest s_end s_src Ld 26 s_space s_retval s_space_addr s_len s_j s_end s_src p' da' :=
      fun s_space_addr s_len s_j p' da' hlt =>
        d26R R base dest s_end s_src Lb Ld hB hD hLb hLd hE0 hE1 hS0 hS1 s_space s_retval s_space_addr s_len s_j p' da'
          (fun hp0 hpL ha0 haL => ih _ (hlt hp0 hpL ha0 haL) s_space s_retval s_space_addr s_len s_j p' da' rfl hp0 hpL ha0
            haL)
    -- the pointer path: b13 at j with ¬ p ≤ j.toInt (d11R's fact), at every len; b26 at p' = 0 + toIntS (sext j)
    have H13 : ∀ (s_len s_j : BitVec 32), ¬ p ≤ s_j.toInt →
        RD R base dest s_end s_src Ld 13 s_space s_retval s_space_addr s_len s_j s_end s_src p da :=
      fun s_len s_j hle =>
        d13R R base dest s_end s_src Lb Ld hB hD hLb hLd hE0 hE1 hS0 hS1 s_space s_retval s_space_addr s_len s_j p da
          (H26 s_space_addr s_len s_j _ da (fun hp0 _ _ _ => by have := sxBP_eq s_j; omega))
    -- the label path: the copy loop's exit at every j and p' and every da' ≥ da, then b25; b26 at (p' + 1, da' + 1)
    have H21 : ∀ (s_space_addr s_len y : BitVec 32) (p' da' : Int), da ≤ da' →
        RP R base dest s_end s_src Ld 21 s_space s_retval s_space_addr s_len y s_end s_src p' da' :=
      fun s_space_addr s_len y p' da' hda =>
        d21R R base dest s_end s_src Lb Ld hB hD hLb hLd hE0 hE1 hS0 hS1 s_space s_retval s_space_addr s_len y p' da'
          (d25R R base dest s_end s_src Lb Ld hB hD hLb hLd hE0 hE1 hS0 hS1 s_space s_retval s_space_addr s_len y (p' + 1) (da' + 1)
            (H26 s_space_addr s_len y (p' + 1) (da' + 1) (fun _ hpL _ haL => by omega)))
    -- b18 at every len and j: space := chk subNsw space j (at every value), then the copy loop entered at da
    have H18 : ∀ (s_len s_j : BitVec 32),
        RP R base dest s_end s_src Ld 18 s_space s_retval s_space_addr s_len s_j s_end s_src p da :=
      fun s_len s_j =>
        d18R R base dest s_end s_src Lb Ld hB hD hLb hLd hE0 hE1 hS0 hS1 s_space s_retval s_space_addr s_len s_j p da
          (fun y => d19L R base dest s_end s_src Lb Ld hB hD hLb hLd hE0 hE1 hS0 hS1 s_space s_retval y s_len da (fun y' p' da' hda => H21 y s_len y' p' da' hda) _ s_j p da rfl
            (le_refl da))
    exact d6R R base dest s_end s_src Lb Ld hB hD hLb hLd hE0 hE1 hS0 hS1 s_space s_retval s_space_addr s_len s_j p da
      (d7R R base dest s_end s_src Lb Ld hB hD hLb hLd hE0 hE1 hS0 hS1 s_space s_retval s_space_addr s_len s_j p da
        (d8R R base dest s_end s_src Lb Ld hB hD hLb hLd hE0 hE1 hS0 hS1 s_space s_retval s_space_addr s_len s_j p da)
        (d9R R base dest s_end s_src Lb Ld hB hD hLb hLd hE0 hE1 hS0 hS1 s_space s_retval s_space_addr s_len s_j p da
          (fun y => d10R R base dest s_end s_src Lb Ld hB hD hLb hLd hE0 hE1 hS0 hS1 s_space s_retval s_space_addr s_len y p da
            (fun y' => d11R R base dest s_end s_src Lb Ld hB hD hLb hLd hE0 hE1 hS0 hS1 s_space s_retval s_space_addr y' y p da
              (d12R R base dest s_end s_src Lb Ld hB hD hLb hLd hE0 hE1 hS0 hS1 s_space s_retval s_space_addr y' y p da) (H13 y' y)))
          (fun y => d11R R base dest s_end s_src Lb Ld hB hD hLb hLd hE0 hE1 hS0 hS1 s_space s_retval s_space_addr s_len y p da
            (d12R R base dest s_end s_src Lb Ld hB hD hLb hLd hE0 hE1 hS0 hS1 s_space s_retval s_space_addr s_len y p da) (H13 s_len y))))
      (d14R R base dest s_end s_src Lb Ld hB hD hLb hLd hE0 hE1 hS0 hS1 s_space s_retval s_space_addr s_len s_j p da
        (d15R R base dest s_end s_src Lb Ld hB hD hLb hLd hE0 hE1 hS0 hS1 s_space s_retval s_space_addr s_len s_j p da
          (fun y => d16R R base dest s_end s_src Lb Ld hB hD hLb hLd hE0 hE1 hS0 hS1 s_space s_retval s_space_addr s_len y p da
            (d17R R base dest s_end s_src Lb Ld hB hD hLb hLd hE0 hE1 hS0 hS1 s_space s_retval s_space_addr s_len y p da) (H18 s_len y))
          (fun y => d17R R base dest s_end s_src Lb Ld hB hD hLb hLd hE0 hE1 hS0 hS1 s_space s_retval s_space_addr s_len y p da))
        (d22R R base dest s_end s_src Lb Ld hB hD hLb hLd hE0 hE1 hS0 hS1 s_space s_retval s_space_addr s_len s_j p da
          (d23R R base dest s_end s_src Lb Ld hB hD hLb hLd hE0 hE1 hS0 hS1 s_space s_retval s_space_addr s_len s_j p da
            (fun y => d24R R base dest s_end s_src Lb Ld hB hD hLb hLd hE0 hE1 hS0 hS1 s_space s_retval s_space_addr y s_j p da))
          (d24R R base dest s_end s_src Lb Ld hB hD hLb hLd hE0 hE1 hS0 hS1 s_space s_retval s_space_addr s_len s_j p da)))

/-- **dnM2_srcR.** Block 0's entry is in range at every state, on every store with region map R: the whole of M2's
  __dn_expand term at stage 3, given base's and dest's lookups, Lb, Ld ≤ 2^60 and 0 ≤ src ≤ end ≤ 65,535. -/
theorem dnM2_srcR (s_space s_retval s_space_addr s_len s_j : BitVec 32) (ea sa p da : Int) :
    SRD R base dest s_end s_src 0 s_space s_retval s_space_addr s_len s_j ea sa p da := by
  have H6 : ∀ (s_space s_retval s_space_addr s_len s_j : BitVec 32) (p da : Int),
      RD R base dest s_end s_src Ld 6 s_space s_retval s_space_addr s_len s_j s_end s_src p da :=
    fun s_space s_retval s_space_addr s_len s_j p da =>
      d6L R base dest s_end s_src Lb Ld hB hD hLb hLd hE0 hE1 hS0 hS1 _ s_space s_retval s_space_addr s_len s_j p da rfl
  have H2 : ∀ (s_space s_retval s_space_addr s_len s_j : BitVec 32) (p da : Int),
      RD R base dest s_end s_src Ld 2 s_space s_retval s_space_addr s_len s_j s_end s_src p da :=
    fun s_space s_retval s_space_addr s_len s_j p da =>
      d2R R base dest s_end s_src Lb Ld hB hD hLb hLd hE0 hE1 hS0 hS1 s_space s_retval s_space_addr s_len s_j p da
        (d3R R base dest s_end s_src Lb Ld hB hD hLb hLd hE0 hE1 hS0 hS1 s_space s_retval s_space_addr s_len s_j p da
          (d4R R base dest s_end s_src Lb Ld hB hD hLb hLd hE0 hE1 hS0 hS1 s_space s_retval s_space_addr s_len s_j p da)
          (d5R R base dest s_end s_src Lb Ld hB hD hLb hLd hE0 hE1 hS0 hS1 s_space s_retval s_space_addr s_len s_j p da
            (H6 s_space s_retval s_space_addr s_len s_j p da)))
        (d4R R base dest s_end s_src Lb Ld hB hD hLb hLd hE0 hE1 hS0 hS1 s_space s_retval s_space_addr s_len s_j p da)
  exact d0R R base dest s_end s_src Lb Ld hB hD hLb hLd hE0 hE1 hS0 hS1 s_space s_retval s_space_addr s_len s_j ea sa p da
    (d1R R base dest s_end s_src Lb Ld hB hD hLb hLd hE0 hE1 hS0 hS1 s_space (BitVec.ofNat 32 0) s_space (BitVec.ofNat 32 4294967295) (BitVec.ofNat 32 0) s_src 0
      (H2 s_space (BitVec.ofNat 32 0) (BitVec.ofNat 32 256) (BitVec.ofNat 32 4294967295) (BitVec.ofNat 32 0) s_src 0))
    (H2 s_space (BitVec.ofNat 32 0) s_space (BitVec.ofNat 32 4294967295) (BitVec.ofNat 32 0) s_src 0)

end

end Brownfield.SRCDNM2

#print axioms Brownfield.SRCDNM2.sxBP_eq
#print axioms Brownfield.SRCDNM2.d19L
#print axioms Brownfield.SRCDNM2.d6L
#print axioms Brownfield.SRCDNM2.dnM2_srcR
