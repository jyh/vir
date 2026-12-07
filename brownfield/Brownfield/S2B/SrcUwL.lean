/-
  STATUS-vir row 827 stage S3b (PREDICTIONS-UNESC-W-X86-S3B; HAND-WRITTEN over the generated block lemmas of S2B/SrcUw.lean):
  the four loops of sudo set_cmnd's FIXED W twin and the assembly from block 0, all at stage 3 (`SrcInRange`).
  - `w3L`, the strlen loop (b3–b4), by strong induction on 2^60 − d7.toNat: each pass reads s_tag[0 + toIntS d7] through the
    dispatch, so d7.toNat < 2^60 (`toNat_lt_of_disp`), and returns at d7 + 1 (`toNat_inc64u`);
  - `w1L`, loop 1 (b1–b6), on (La − av).toNat: b6's probe reads NewArgv[av] (av < La), back to b1 at av + 1;
  - `w13L`, the unescape loop (b13–b22), on (Lc − to).toNat: b22's probe reads call[to] (to < Lc), back to b13 at to + 1;
    b19's from + 1 and b22's are bounded by their dispatch's read (SrcUw's SU2 premises);
  - `w11L`, loop 2 (b11–b26), on (La − av).toNat: b26's probe, back to b11 at av + 1; its exit b27 at every tag;
  - `uw_srcR`: block 0's entry is in range at EVERY state, on every store with region map R, given the four regions' lookups
    and La, Lc, L1, L2 ≤ 2^60.
  DECLARED (the helm's condition, @130,049,419): under --in-tag the caller's pointer array holds TAGS (0 NULL, j the caller's
  string s_j), not addresses, at x86 too, so the program is not byte-for-byte sudo's caller.
-/
import Brownfield.S2B.SrcUw

namespace Brownfield.SRCUW
open VIRC VIRL1 VIRL2 Brownfield Brownfield.SR Brownfield.SRS Brownfield.SRN

/-- `toNat` of a 64-bit counter plus one, below 2^63 (SrcWj2's `toNat_inc64` at W's `+ 1`). -/
theorem toNat_inc64u (x : BitVec 64) (h : x.toNat < 9223372036854775808) : (x + 1).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add]
  have h1 : (1 : BitVec 64).toNat = 1 := rfl
  rw [h1]
  exact Nat.mod_eq_of_lt (by omega)

section
variable (R : Finmap (fun _ : Int => Nat)) (NewArgv call s1 s2 : Int) (La Lc L1 L2 : Nat)
    (hNA : R.lookup NewArgv = some La) (hCL : R.lookup call = some Lc) (hS1 : R.lookup s1 = some L1) (hS2 : R.lookup s2 = some L2)
    (hLa : La ≤ 2 ^ 60) (hLc : Lc ≤ 2 ^ 60) (hL1 : L1 ≤ 2 ^ 60) (hL2 : L2 ≤ 2 ^ 60)
include hNA hCL hS1 hS2 hLa hLc hL1 hL2

/-- The strlen loop at block 3, by strong induction on 2^60 − d7.toNat; its exit, block 5, is H5 at every d7. -/
theorem w3L (s_size : BitVec 64) (s_av s_to s_from s_retval : Int) (s_retval_nul : Bool) (s_from_tag : Int)
    (H5 : ∀ d : BitVec 64, SU1 R NewArgv call s1 s2 La Lc 5 s_size d s_av s_to s_from s_retval s_retval_nul s_from_tag) :
    ∀ (k : Nat) (d : BitVec 64), k = 1152921504606846976 - d.toNat →
      SU1 R NewArgv call s1 s2 La Lc 3 s_size d s_av s_to s_from s_retval s_retval_nul s_from_tag := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro d hk
    refine w3R R NewArgv call s1 s2 La Lc L1 L2 hNA hCL hS1 hS2 hLa hLc hL1 hL2 s_size d s_av s_to s_from s_retval
      s_retval_nul s_from_tag (fun hd => ?_) (H5 d)
    have hd' : d.toNat < 1152921504606846976 := hd
    exact w4R R NewArgv call s1 s2 La Lc L1 L2 hNA hCL hS1 hS2 hLa hLc hL1 hL2 s_size d s_av s_to s_from s_retval
      s_retval_nul s_from_tag (ih _ (by rw [toNat_inc64u d (by omega)]; omega) (d + 1) rfl)

/-- Loop 1 at block 1, by strong induction on (La − av).toNat; its exit, block 7, is H7 at every size, d7 and av. -/
theorem w1L (s_to s_from s_retval : Int) (s_retval_nul : Bool) (s_from_tag : Int)
    (H7 : ∀ (sz d : BitVec 64) (a : Int), SRU R NewArgv call s1 s2 7 sz d a s_to s_from s_retval s_retval_nul s_from_tag) :
    ∀ (k : Nat) (sz d : BitVec 64) (a : Int), k = (La - a).toNat →
      SU1 R NewArgv call s1 s2 La Lc 1 sz d a s_to s_from s_retval s_retval_nul s_from_tag := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro sz d a hk
    refine w1R R NewArgv call s1 s2 La Lc L1 L2 hNA hCL hS1 hS2 hLa hLc hL1 hL2 sz d a s_to s_from s_retval s_retval_nul
      s_from_tag ?_ (H7 sz d a)
    refine w2R R NewArgv call s1 s2 La Lc L1 L2 hNA hCL hS1 hS2 hLa hLc hL1 hL2 sz d a s_to s_from s_retval s_retval_nul
      s_from_tag ?_
    refine w3L R NewArgv call s1 s2 La Lc L1 L2 hNA hCL hS1 hS2 hLa hLc hL1 hL2 sz a s_to s_from s_retval s_retval_nul
      s_from_tag (fun d' => ?_) _ 0 rfl
    refine w5R R NewArgv call s1 s2 La Lc L1 L2 hNA hCL hS1 hS2 hLa hLc hL1 hL2 sz d' a s_to s_from s_retval s_retval_nul
      s_from_tag ?_
    refine w6R R NewArgv call s1 s2 La Lc L1 L2 hNA hCL hS1 hS2 hLa hLc hL1 hL2 (sz + (d' + 1)) d' a s_to s_from s_retval
      s_retval_nul s_from_tag ?_
    intro ha0 haL
    exact ih _ (by omega) _ _ (a + 1) rfl ha0 haL

/-- The unescape loop at block 13, by strong induction on (Lc − to).toNat; its exit, block 23, is H23 at every to and from. -/
theorem w13L (s_size s_d7 : BitVec 64) (s_av s_retval : Int) (s_retval_nul : Bool) (s_from_tag : Int)
    (H23 : ∀ (t f : Int), SU2 R NewArgv call s1 s2 La Lc 23 s_size s_d7 s_av t f s_retval s_retval_nul s_from_tag) :
    ∀ (k : Nat) (t f : Int), k = (Lc - t).toNat →
      SU2 R NewArgv call s1 s2 La Lc 13 s_size s_d7 s_av t f s_retval s_retval_nul s_from_tag := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro t f hk
    have H20 : ∀ f' : Int, SU2 R NewArgv call s1 s2 La Lc 20 s_size s_d7 s_av t f' s_retval s_retval_nul s_from_tag :=
      fun f' => w20R R NewArgv call s1 s2 La Lc L1 L2 hNA hCL hS1 hS2 hLa hLc hL1 hL2 s_size s_d7 s_av t f' s_retval
        s_retval_nul s_from_tag
        (w21R R NewArgv call s1 s2 La Lc L1 L2 hNA hCL hS1 hS2 hLa hLc hL1 hL2 s_size s_d7 s_av t f' s_retval s_retval_nul
          s_from_tag)
        (w22R R NewArgv call s1 s2 La Lc L1 L2 hNA hCL hS1 hS2 hLa hLc hL1 hL2 s_size s_d7 s_av t f' s_retval s_retval_nul
          s_from_tag (fun ha0 haL ht0 htL hf0 hfL => ih _ (by omega) (t + 1) (f' + 1) rfl ha0 haL ht0 htL hf0 hfL))
    have H19 := w19R R NewArgv call s1 s2 La Lc L1 L2 hNA hCL hS1 hS2 hLa hLc hL1 hL2 s_size s_d7 s_av t f s_retval
      s_retval_nul s_from_tag (H20 (f + 1))
    exact w13R R NewArgv call s1 s2 La Lc L1 L2 hNA hCL hS1 hS2 hLa hLc hL1 hL2 s_size s_d7 s_av t f s_retval s_retval_nul
      s_from_tag
      (w14R R NewArgv call s1 s2 La Lc L1 L2 hNA hCL hS1 hS2 hLa hLc hL1 hL2 s_size s_d7 s_av t f s_retval s_retval_nul
        s_from_tag
        (w15R R NewArgv call s1 s2 La Lc L1 L2 hNA hCL hS1 hS2 hLa hLc hL1 hL2 s_size s_d7 s_av t f s_retval s_retval_nul
          s_from_tag
          (w16R R NewArgv call s1 s2 La Lc L1 L2 hNA hCL hS1 hS2 hLa hLc hL1 hL2 s_size s_d7 s_av t f s_retval s_retval_nul
            s_from_tag
            (w17R R NewArgv call s1 s2 La Lc L1 L2 hNA hCL hS1 hS2 hLa hLc hL1 hL2 s_size s_d7 s_av t f s_retval
              s_retval_nul s_from_tag
              (w18R R NewArgv call s1 s2 La Lc L1 L2 hNA hCL hS1 hS2 hLa hLc hL1 hL2 s_size s_d7 s_av t f s_retval
                s_retval_nul s_from_tag H19 (H20 f))
              H19)
            (H20 f))
          (H20 f))
        (H20 f))
      (H23 t f)

/-- Loop 2 at block 11, by strong induction on (La − av).toNat, at every to, from and tag; its exit is block 27. -/
theorem w11L (s_size s_d7 : BitVec 64) (s_retval : Int) (s_retval_nul : Bool) :
    ∀ (k : Nat) (a t f g : Int), k = (La - a).toNat →
      SU3 R NewArgv call s1 s2 La Lc 11 s_size s_d7 a t f s_retval s_retval_nul g := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro a t f g hk
    refine w11R R NewArgv call s1 s2 La Lc L1 L2 hNA hCL hS1 hS2 hLa hLc hL1 hL2 s_size s_d7 a t f s_retval s_retval_nul g
      (fun tg => ?_)
      (fun tg => w27R R NewArgv call s1 s2 La Lc L1 L2 hNA hCL hS1 hS2 hLa hLc hL1 hL2 s_size s_d7 a t 0 s_retval
        s_retval_nul tg)
    refine w12R R NewArgv call s1 s2 La Lc L1 L2 hNA hCL hS1 hS2 hLa hLc hL1 hL2 s_size s_d7 a t 0 s_retval s_retval_nul tg ?_
    refine w13L R NewArgv call s1 s2 La Lc L1 L2 hNA hCL hS1 hS2 hLa hLc hL1 hL2 s_size s_d7 a s_retval s_retval_nul tg
      (fun t' f' => ?_) _ t 0 rfl
    refine w23R R NewArgv call s1 s2 La Lc L1 L2 hNA hCL hS1 hS2 hLa hLc hL1 hL2 s_size s_d7 a t' f' s_retval s_retval_nul tg
      (w24R R NewArgv call s1 s2 La Lc L1 L2 hNA hCL hS1 hS2 hLa hLc hL1 hL2 s_size s_d7 a t' f' s_retval s_retval_nul tg) ?_
    refine w25R R NewArgv call s1 s2 La Lc L1 L2 hNA hCL hS1 hS2 hLa hLc hL1 hL2 s_size s_d7 a t' f' s_retval s_retval_nul tg ?_
    refine w26R R NewArgv call s1 s2 La Lc L1 L2 hNA hCL hS1 hS2 hLa hLc hL1 hL2 s_size s_d7 a (t' + 1) f' s_retval
      s_retval_nul tg ?_
    intro ha0 haL ht0 htL
    exact ih _ (by omega) (a + 1) (t' + 1) f' tg rfl ha0 haL ht0 htL

/-- **uw_srcR.** Block 0's entry is in range at every state, on every store with region map R: the whole of W's term at
  stage 3, given the four regions' lookups and La, Lc, L1, L2 ≤ 2^60. -/
theorem uw_srcR (s_size s_d7 : BitVec 64) (s_av s_to s_from s_retval : Int) (s_retval_nul : Bool) (s_from_tag : Int) :
    SRU R NewArgv call s1 s2 0 s_size s_d7 s_av s_to s_from s_retval s_retval_nul s_from_tag := by
  refine w0R R NewArgv call s1 s2 La Lc L1 L2 hNA hCL hS1 hS2 hLa hLc hL1 hL2 s_size s_d7 s_av s_to s_from s_retval
    s_retval_nul s_from_tag ?_
  refine w1L R NewArgv call s1 s2 La Lc L1 L2 hNA hCL hS1 hS2 hLa hLc hL1 hL2 0 0 0 false 0 (fun sz d a => ?_) _ 0 0 1 rfl
  refine w7R R NewArgv call s1 s2 La Lc L1 L2 hNA hCL hS1 hS2 hLa hLc hL1 hL2 sz d a 0 0 0 false 0 ?_
    (w9R R NewArgv call s1 s2 La Lc L1 L2 hNA hCL hS1 hS2 hLa hLc hL1 hL2 sz d a 0 0 0 false 0)
  refine w8R R NewArgv call s1 s2 La Lc L1 L2 hNA hCL hS1 hS2 hLa hLc hL1 hL2 sz d a 0 0 0 false 0
    (w9R R NewArgv call s1 s2 La Lc L1 L2 hNA hCL hS1 hS2 hLa hLc hL1 hL2 sz d a 0 0 0 false 0) ?_
  refine w10R R NewArgv call s1 s2 La Lc L1 L2 hNA hCL hS1 hS2 hLa hLc hL1 hL2 sz d a 0 0 0 false 0 ?_
  exact w11L R NewArgv call s1 s2 La Lc L1 L2 hNA hCL hS1 hS2 hLa hLc hL1 hL2 sz d 0 false _ 1 0 0 0 rfl

end

end Brownfield.SRCUW

#print axioms Brownfield.SRCUW.toNat_inc64u
#print axioms Brownfield.SRCUW.w3L
#print axioms Brownfield.SRCUW.w1L
#print axioms Brownfield.SRCUW.w13L
#print axioms Brownfield.SRCUW.w11L
#print axioms Brownfield.SRCUW.uw_srcR
