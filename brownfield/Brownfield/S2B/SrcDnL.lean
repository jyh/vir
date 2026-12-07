/-
  STATUS-vir row 850 stage S3b (PREDICTIONS-DN-X86-S3B; HAND-WRITTEN over the generated block lemmas of S2B/SrcDn.lean): the
  two loops of musl v1.1.2 __dn_expand's hardened term and the assembly from block 0, all at stage 3 (`SrcInRange`).
  - `d21L`, the copy loop (b21 ⇄ b22), by strong induction on (Ld − dest.addr).toNat: b22's probe reads dest[dest.addr]
    (dest.addr < Ld), back to b21 at dest.addr + 1; its exit, b23, is a hypothesis at every j, p and dest.addr;
  - `d7L`, the outer loop (b7 … b29), by strong induction on (end + 1 − iv).toNat at the ghost iv (i = ofInt 32 iv): b7 is
    decided by cases (iv < end hands the body its fact), b29 steps i to ofInt 32 (iv + 2); every exit is the return;
  - `dn_srcR`: block 0's entry is in range at EVERY state, on every store with region map R, given base's and dest's lookups,
    Lb, Ld ≤ 2^60 and 0 ≤ src ≤ end ≤ 65,535 (B1, MsgLen).
  ASSUMED (B1, T's ONE-REGION rule): end and src are offsets into base's region within its length.
-/
import Brownfield.S2B.SrcDn

namespace Brownfield.SRCDN
open VIRC VIRL1 VIRL2 Brownfield Brownfield.SR Brownfield.SRS Brownfield.SRN

/-- The counter's first value, at plain width: b6 writes `i := 0`, d7L states i as `ofInt 32 iv`. Stated OUTSIDE the section
  (ADDENDUM 3: inside it, `include` gave it the fifteen section variables as arguments, and `rw` left them as goals, bf-970). -/
theorem ofInt0_ofNat0 : BitVec.ofInt 32 0 = BitVec.ofNat 32 0 := by decide

section
variable (R : Finmap (fun _ : Int => Nat)) (base dest s_end s_src : Int) (Lb Ld : Nat)
    (hB : R.lookup base = some Lb) (hD : R.lookup dest = some Ld) (hLb : Lb ≤ 2 ^ 60) (hLd : Ld ≤ 2 ^ 60)
    (hE0 : 0 ≤ s_end) (hE1 : s_end ≤ 65535) (hS0 : 0 ≤ s_src) (hS1 : s_src ≤ s_end)
include hB hD hLb hLd hE0 hE1 hS0 hS1

/-- The copy loop at block 21, by strong induction on (Ld − dest.addr).toNat; its exit, block 23, is H23 at every j, p and
  dest.addr. -/
theorem d21L (s_space s_retval s_space_addr s_len s_i : BitVec 32) (dend : Int) (s_cond : BitVec 32)
    (H23 : ∀ (y : BitVec 32) (p da : Int), RP R base dest s_end s_src Ld 23 s_space s_retval s_space_addr s_len s_i y s_end
      s_src p dend da s_cond) :
    ∀ (k : Nat) (j : BitVec 32) (p da : Int), k = ((Ld : Int) - da).toNat →
      RP R base dest s_end s_src Ld 21 s_space s_retval s_space_addr s_len s_i j s_end s_src p dend da s_cond := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro j p da hk
    exact d21R R base dest s_end s_src Lb Ld hB hD hLb hLd hE0 hE1 hS0 hS1 s_space s_retval s_space_addr s_len s_i j p dend
      da s_cond
      (fun y => d22R R base dest s_end s_src Lb Ld hB hD hLb hLd hE0 hE1 hS0 hS1 s_space s_retval s_space_addr s_len s_i y p
        dend da s_cond
        (fun hp0 hpL hd0 hdL ha0 haL => ih _ (by omega) y (p + 1) (da + 1) rfl hp0 hpL hd0 hdL ha0 haL))
      (fun y => H23 y p da)

/-- The outer loop at block 7, by strong induction on (end + 1 − iv).toNat, at i = ofInt 32 iv and every other slot. -/
theorem d7L : ∀ (k : Nat) (iv : Int) (s_space s_retval s_space_addr s_len s_j : BitVec 32) (p dend da : Int)
    (s_cond : BitVec 32), k = (s_end + 1 - iv).toNat → 0 ≤ iv → iv ≤ s_end + 1 →
      RD R base dest s_end s_src Ld 7 s_space s_retval s_space_addr s_len (BitVec.ofInt 32 iv) s_j s_end s_src p dend da
        s_cond := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro iv s_space s_retval s_space_addr s_len s_j p dend da s_cond hk hi0 hie
    refine d7R R base dest s_end s_src Lb Ld hB hD hLb hLd hE0 hE1 hS0 hS1 s_space s_retval s_space_addr s_len iv s_j p
      dend da s_cond (fun hlt => ?_)
      (d30R R base dest s_end s_src Lb Ld hB hD hLb hLd hE0 hE1 hS0 hS1 s_space s_retval s_space_addr s_len
        (BitVec.ofInt 32 iv) s_j p dend da s_cond) hi0 hie
    -- b29 at iv (any other slot): back to the loop at iv + 2
    have H29 : ∀ (s_space s_retval s_space_addr s_len s_j : BitVec 32) (p dend da : Int) (s_cond : BitVec 32),
        RD R base dest s_end s_src Ld 29 s_space s_retval s_space_addr s_len (BitVec.ofInt 32 iv) s_j s_end s_src p dend da
          s_cond :=
      fun s_space s_retval s_space_addr s_len s_j p dend da s_cond =>
        d29R R base dest s_end s_src Lb Ld hB hD hLb hLd hE0 hE1 hS0 hS1 s_space s_retval s_space_addr s_len iv s_j p dend
          da s_cond
          (fun h0 h1 => ih _ (by omega) (iv + 2) s_space s_retval s_space_addr s_len s_j p dend da s_cond rfl h0 h1) hi0 hlt
    have H28 : ∀ (s_space s_retval s_space_addr s_len s_j : BitVec 32) (p dend da : Int) (s_cond : BitVec 32),
        RD R base dest s_end s_src Ld 28 s_space s_retval s_space_addr s_len (BitVec.ofInt 32 iv) s_j s_end s_src p dend da
          s_cond :=
      fun s_space s_retval s_space_addr s_len s_j p dend da s_cond =>
        d28R R base dest s_end s_src Lb Ld hB hD hLb hLd hE0 hE1 hS0 hS1 s_space s_retval s_space_addr s_len
          (BitVec.ofInt 32 iv) s_j p dend da s_cond (H29 s_space s_retval s_space_addr s_len s_j p dend da s_cond)
    -- b13 at every len and j (b11's and b12's successors)
    have H13 : ∀ (s_len s_j : BitVec 32), RD R base dest s_end s_src Ld 13 s_space s_retval s_space_addr s_len
        (BitVec.ofInt 32 iv) s_j s_end s_src p dend da s_cond :=
      fun s_len s_j =>
        d13R R base dest s_end s_src Lb Ld hB hD hLb hLd hE0 hE1 hS0 hS1 s_space s_retval s_space_addr s_len
          (BitVec.ofInt 32 iv) s_j p dend da s_cond
          (d14R R base dest s_end s_src Lb Ld hB hD hLb hLd hE0 hE1 hS0 hS1 s_space s_retval s_space_addr s_len
            (BitVec.ofInt 32 iv) s_j p dend da s_cond)
          (d15R R base dest s_end s_src Lb Ld hB hD hLb hLd hE0 hE1 hS0 hS1 s_space s_retval s_space_addr s_len
            (BitVec.ofInt 32 iv) s_j p dend da s_cond
            (fun q => H28 s_space s_retval s_space_addr s_len s_j q dend da s_cond))
    -- b23, the copy loop's exit, at every j, p and dest.addr: b27, then b28
    have H23 : ∀ (y : BitVec 32) (p da : Int), RP R base dest s_end s_src Ld 23 s_space s_retval s_space_addr s_len
        (BitVec.ofInt 32 iv) y s_end s_src p dend da s_cond :=
      fun y p da =>
        d23R R base dest s_end s_src Lb Ld hB hD hLb hLd hE0 hE1 hS0 hS1 s_space s_retval s_space_addr s_len
          (BitVec.ofInt 32 iv) y p dend da s_cond
          (d27R R base dest s_end s_src Lb Ld hB hD hLb hLd hE0 hE1 hS0 hS1 s_space s_retval s_space_addr s_len
            (BitVec.ofInt 32 iv) y (p + 1) dend (da + 1) s_cond
            (H28 s_space s_retval s_space_addr s_len y (p + 1) dend (da + 1) s_cond))
    exact d8R R base dest s_end s_src Lb Ld hB hD hLb hLd hE0 hE1 hS0 hS1 s_space s_retval s_space_addr s_len
      (BitVec.ofInt 32 iv) s_j p dend da s_cond
      (d9R R base dest s_end s_src Lb Ld hB hD hLb hLd hE0 hE1 hS0 hS1 s_space s_retval s_space_addr s_len
        (BitVec.ofInt 32 iv) s_j p dend da s_cond
        (d10R R base dest s_end s_src Lb Ld hB hD hLb hLd hE0 hE1 hS0 hS1 s_space s_retval s_space_addr s_len
          (BitVec.ofInt 32 iv) s_j p dend da s_cond)
        (d11R R base dest s_end s_src Lb Ld hB hD hLb hLd hE0 hE1 hS0 hS1 s_space s_retval s_space_addr s_len
          (BitVec.ofInt 32 iv) s_j p dend da s_cond
          (fun y => d12R R base dest s_end s_src Lb Ld hB hD hLb hLd hE0 hE1 hS0 hS1 s_space s_retval s_space_addr s_len
            (BitVec.ofInt 32 iv) y p dend da s_cond (fun y' => H13 y' y))
          (fun y => H13 s_len y)))
      (d16R R base dest s_end s_src Lb Ld hB hD hLb hLd hE0 hE1 hS0 hS1 s_space s_retval s_space_addr s_len
        (BitVec.ofInt 32 iv) s_j p dend da s_cond
        (d17R R base dest s_end s_src Lb Ld hB hD hLb hLd hE0 hE1 hS0 hS1 s_space s_retval s_space_addr s_len
          (BitVec.ofInt 32 iv) s_j p dend da s_cond
          (fun y => d18R R base dest s_end s_src Lb Ld hB hD hLb hLd hE0 hE1 hS0 hS1 s_space s_retval s_space_addr s_len
            (BitVec.ofInt 32 iv) y p dend da s_cond
            (d19R R base dest s_end s_src Lb Ld hB hD hLb hLd hE0 hE1 hS0 hS1 s_space s_retval s_space_addr s_len
              (BitVec.ofInt 32 iv) y p dend da s_cond)
            (d20R R base dest s_end s_src Lb Ld hB hD hLb hLd hE0 hE1 hS0 hS1 s_space s_retval s_space_addr s_len
              (BitVec.ofInt 32 iv) y p dend da s_cond
              (d21L R base dest s_end s_src Lb Ld hB hD hLb hLd hE0 hE1 hS0 hS1 s_space s_retval s_space_addr s_len
                (BitVec.ofInt 32 iv) dend s_cond H23 _ y p da rfl)))
          (fun y => d19R R base dest s_end s_src Lb Ld hB hD hLb hLd hE0 hE1 hS0 hS1 s_space s_retval s_space_addr s_len
            (BitVec.ofInt 32 iv) y p dend da s_cond))
        (d24R R base dest s_end s_src Lb Ld hB hD hLb hLd hE0 hE1 hS0 hS1 s_space s_retval s_space_addr s_len
          (BitVec.ofInt 32 iv) s_j p dend da s_cond
          (d25R R base dest s_end s_src Lb Ld hB hD hLb hLd hE0 hE1 hS0 hS1 s_space s_retval s_space_addr s_len
            (BitVec.ofInt 32 iv) s_j p dend da s_cond
            (fun y => d26R R base dest s_end s_src Lb Ld hB hD hLb hLd hE0 hE1 hS0 hS1 s_space s_retval s_space_addr y
              (BitVec.ofInt 32 iv) s_j p dend da s_cond))
          (d26R R base dest s_end s_src Lb Ld hB hD hLb hLd hE0 hE1 hS0 hS1 s_space s_retval s_space_addr s_len
            (BitVec.ofInt 32 iv) s_j p dend da s_cond)))

/-- **dn_srcR.** Block 0's entry is in range at every state, on every store with region map R: the whole of musl's
  __dn_expand term at stage 3, given base's and dest's lookups, Lb, Ld ≤ 2^60 and 0 ≤ src ≤ end ≤ 65,535. -/
theorem dn_srcR (s_space s_retval s_space_addr s_len s_i s_j : BitVec 32) (en src p dend da : Int) (s_cond : BitVec 32) :
    SRD R base dest s_end s_src 0 s_space s_retval s_space_addr s_len s_i s_j en src p dend da s_cond := by
  have H7 : ∀ (s_space s_retval s_space_addr s_len s_j : BitVec 32) (p dend da : Int) (s_cond : BitVec 32),
      RD R base dest s_end s_src Ld 7 s_space s_retval s_space_addr s_len (BitVec.ofNat 32 0) s_j s_end s_src p dend da
        s_cond := by
    intro s_space s_retval s_space_addr s_len s_j p dend da s_cond
    have h := d7L R base dest s_end s_src Lb Ld hB hD hLb hLd hE0 hE1 hS0 hS1 _ 0 s_space s_retval s_space_addr s_len s_j
      p dend da s_cond rfl (le_refl 0) (by omega)
    rwa [ofInt0_ofNat0] at h
  have H3 : ∀ (s_space s_retval s_space_addr s_len s_i s_j : BitVec 32) (p dend da : Int) (s_cond : BitVec 32),
      RD R base dest s_end s_src Ld 3 s_space s_retval s_space_addr s_len s_i s_j s_end s_src p dend da s_cond :=
    fun s_space s_retval s_space_addr s_len s_i s_j p dend da s_cond =>
      d3R R base dest s_end s_src Lb Ld hB hD hLb hLd hE0 hE1 hS0 hS1 s_space s_retval s_space_addr s_len s_i s_j p dend da
        s_cond
        (fun d => d4R R base dest s_end s_src Lb Ld hB hD hLb hLd hE0 hE1 hS0 hS1 s_space s_retval s_space_addr
          (BitVec.ofNat 32 4294967295) s_i s_j p d da s_cond
          (d5R R base dest s_end s_src Lb Ld hB hD hLb hLd hE0 hE1 hS0 hS1 s_space s_retval s_space_addr
            (BitVec.ofNat 32 4294967295) s_i s_j p d da s_cond)
          (d6R R base dest s_end s_src Lb Ld hB hD hLb hLd hE0 hE1 hS0 hS1 s_space s_retval s_space_addr
            (BitVec.ofNat 32 4294967295) s_i s_j p d da s_cond
            (H7 s_space s_retval s_space_addr (BitVec.ofNat 32 4294967295) s_j p d da s_cond)))
        (fun d => d5R R base dest s_end s_src Lb Ld hB hD hLb hLd hE0 hE1 hS0 hS1 s_space s_retval s_space_addr
          (BitVec.ofNat 32 4294967295) s_i s_j p d da s_cond)
  exact d0R R base dest s_end s_src Lb Ld hB hD hLb hLd hE0 hE1 hS0 hS1 s_space s_retval s_space_addr s_len s_i s_j en src p
    dend da s_cond
    (d1R R base dest s_end s_src Lb Ld hB hD hLb hLd hE0 hE1 hS0 hS1 s_space (BitVec.ofNat 32 0) s_space
      (BitVec.ofNat 32 0) (BitVec.ofNat 32 0) (BitVec.ofNat 32 0) s_src 0 0 s_cond
      (H3 s_space (BitVec.ofNat 32 0) s_space (BitVec.ofNat 32 0) (BitVec.ofNat 32 0) (BitVec.ofNat 32 0) s_src 0 0
        (BitVec.ofNat 32 254)))
    (d2R R base dest s_end s_src Lb Ld hB hD hLb hLd hE0 hE1 hS0 hS1 s_space (BitVec.ofNat 32 0) s_space
      (BitVec.ofNat 32 0) (BitVec.ofNat 32 0) (BitVec.ofNat 32 0) s_src 0 0 s_cond
      (H3 s_space (BitVec.ofNat 32 0) s_space (BitVec.ofNat 32 0) (BitVec.ofNat 32 0) (BitVec.ofNat 32 0) s_src 0 0 s_space))

end

end Brownfield.SRCDN

#print axioms Brownfield.SRCDN.d21L
#print axioms Brownfield.SRCDN.d7L
#print axioms Brownfield.SRCDN.ofInt0_ofNat0
#print axioms Brownfield.SRCDN.dn_srcR
