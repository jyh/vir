/-
  STATUS-vir row 709 step 2 (PREDICTIONS-CARES-SAFE, 9f3dc4f): p2's writer, c-ares 1.12.0's cares_encode_fixed (its own
  `size_t len`; ERRATUM E1), is memory-safe at L2 over T's UNMODIFIED --movechk term (TL_cares_encode_fixed_mc.lean, generated),
  from a zero of name at any z inside its region and a room of z + 2 bytes.
  THIS FILE IS THE SKELETON (164th head): the chain, the default, the state, and the straight-line exits (blocks 32, 6, 17, 31,
  30, 28). The three loop lemmas (outer at block 4, count at 8, copy at 19) and the claim come next.
-/
import Brownfield.GreenUnesc1
import Brownfield.TL_cares_encode_fixed_mc

namespace Brownfield.CS
open VIRC VIRL1 VIRL2
open Brownfield.SL (sext8_ne not_dec_true post_ex)
open Brownfield.SU (PostU bv room_lt)

def DlC : Tm₂ := raiseT tl_cares_encode_fixed_mc_body
def FatC : Atom₂ := .fix tunit tunit DlC

/-- T's dispatcher for cares_encode_fixed is a `chain` of 32 tested blocks and a default (kernel-checked, every tag). -/
theorem cs_chain : tl_cares_encode_fixed_mc_body =
    chain 0 (splitN 64 tl_cares_encode_fixed_mc_body).1 (splitN 64 tl_cares_encode_fixed_mc_body).2 := rfl
example : (splitN 64 tl_cares_encode_fixed_mc_body).1.length = 32 := rfl

/-- Block 32, `return`, is the chain's default (spliced by tools/splice_default.py, never typed): retval is index 1. -/
def dRetC : Code := (.ret (.fst (.snd (.var 0))))
theorem cs_default : (splitN 64 tl_cares_encode_fixed_mc_body).2 = dRetC := rfl

theorem FatC_subst (k : Nat) (v : Atom₂) : Atom.subst FatC k v = FatC :=
  Atom.subst_wfB FatC v (n := 0) rfl (Nat.zero_le k)

def bv32 (x : BitVec 32) : Atom₂ := .const (.bits .w32 x)

/-- T's state: the tag, retval (`bits 32`), len (`bits 64`), the offsets of q, name.addr and p, q0's and name's capabilities,
  and the two short-circuit phis (blocks 10 and 21). -/
def sC (n : Nat) (rv : BitVec 32) (ln : BitVec 64) (t m p : Int) (u w : Int) (b15 b31 : Bool) : Atom₂ :=
  .pair (.const (.int n)) (.pair (bv32 rv) (.pair (bv ln) (.pair (.const (.int t)) (.pair (.const (.int m))
    (.pair (.const (.int p)) (.pair (.const (.cap u)) (.pair (.const (.cap w))
      (.pair (.const (.bool b15)) (.pair (.const (.bool b31)) (.const (.int 0)))))))))))

/-- The triple from block n's entry, with q0's contents g. -/
def TC (name q0 : Int) (Ln Lq : Nat) (fn : Int → Int) (n : Nat) (rv : BitVec 32) (ln : BitVec 64) (t m p : Int)
    (b15 b31 : Bool) (g : Int → Int) : Prop :=
  Triple (RegionAt name Ln fn ∗ RegionAt q0 Lq g) (.app FatC (sC n rv ln t m p q0 name b15 b31)) (PostU name q0 Ln Lq fn)

theorem goC {P : Assn} {Q : Atom₂ → Assn} {a v : Atom₂} {c : Code} (t : Nat) (ha : Atom.eval a = some v)
    (hv : Atom.eval (.fst (Atom.subst v 0 FatC)) = some (.const (.int t)))
    (hb : (splitN 64 tl_cares_encode_fixed_mc_body).1[t]? = some c)
    (h : Triple P (((raiseT c).subst 0 v).subst 0 FatC) Q) : Triple P (.app FatC a) Q :=
  enter t cs_chain ha hv hb h

theorem goRC {P : Assn} {Q : Atom₂ → Assn} {a v : Atom₂} (ha : Atom.eval a = some v)
    (hv : Atom.eval (.fst (Atom.subst v 0 FatC)) = some (.const (.int 32)))
    (h : Triple P (((raiseT dRetC).subst 0 v).subst 0 FatC) Q) : Triple P (.app FatC a) Q := by
  rw [← cs_default] at h
  exact enter_default 32 cs_chain ha hv rfl h

theorem jC {P : Assn} {Q : Atom₂ → Assn} {a a' v : Atom₂} (h : Triple P (.app FatC a') Q)
    (ha : Atom.eval a = some v) (ha' : Atom.eval a' = some v) : Triple P (.app FatC a) Q :=
  jump_congr h ha ha'

section
variable (name q0 : Int) (Ln Lq : Nat) (fn : Int → Int)

/-- Block 32 (return): `ret retval`, into PostU. -/
theorem d32 (rv : BitVec 32) (ln : BitVec 64) (t m p : Int) (b15 b31 : Bool) (g : Int → Int) :
    TC name q0 Ln Lq fn 32 rv ln t m p b15 b31 g := by
  unfold TC; refine goRC rfl rfl ?_; unfold dRetC
  vrunV FatC_subst; exact ret_rule' rfl (fun _ h => post_ex h)

/-- Block 6 (if.then9, an empty label) and block 17 (if.then29, a label over 63 bytes): retval := -1, then block 32. -/
theorem d6 (rv : BitVec 32) (ln : BitVec 64) (t m p : Int) (b15 b31 : Bool) (g : Int → Int) :
    TC name q0 Ln Lq fn 6 rv ln t m p b15 b31 g := by
  unfold TC; refine goC 6 rfl rfl rfl ?_; vrunV FatC_subst
  exact jC (d32 name q0 Ln Lq fn _ _ _ _ _ _ _ g) rfl rfl

theorem d17 (rv : BitVec 32) (ln : BitVec 64) (t m p : Int) (b15 b31 : Bool) (g : Int → Int) :
    TC name q0 Ln Lq fn 17 rv ln t m p b15 b31 g := by
  unfold TC; refine goC 17 rfl rfl rfl ?_; vrunV FatC_subst
  exact jC (d32 name q0 Ln Lq fn _ _ _ _ _ _ _ g) rfl rfl

/-- Block 31 (while.end): `*q++ = 0` at t < Lq (its probe reads q0[t]), retval := (int)(q − q0), then block 32. -/
theorem d31 (rv : BitVec 32) (ln : BitVec 64) (t m p : Int) (b15 b31 : Bool) (g : Int → Int) (h0 : 0 ≤ t)
    (htL : t < (Lq : Int)) : TC name q0 Ln Lq fn 31 rv ln t m p b15 b31 g := by
  unfold TC; refine goC 31 rfl rfl rfl ?_; vrunV FatC_subst
  exact jC (d32 name q0 Ln Lq fn _ _ _ _ _ _ _ _) rfl rfl

/-- Blocks 30 (while.end.loopexit) and 28 (if.then58): straight to block 31. -/
theorem d30 (rv : BitVec 32) (ln : BitVec 64) (t m p : Int) (b15 b31 : Bool) (g : Int → Int) (h0 : 0 ≤ t)
    (htL : t < (Lq : Int)) : TC name q0 Ln Lq fn 30 rv ln t m p b15 b31 g := by
  unfold TC; refine goC 30 rfl rfl rfl ?_; vrunV FatC_subst
  exact jC (d31 name q0 Ln Lq fn _ _ _ _ _ _ _ g h0 htL) rfl rfl

theorem d28 (rv : BitVec 32) (ln : BitVec 64) (t m p : Int) (b15 b31 : Bool) (g : Int → Int) (h0 : 0 ≤ t)
    (htL : t < (Lq : Int)) : TC name q0 Ln Lq fn 28 rv ln t m p b15 b31 g := by
  unfold TC; refine goC 28 rfl rfl rfl ?_; vrunV FatC_subst
  exact jC (d31 name q0 Ln Lq fn _ _ _ _ _ _ _ g h0 htL) rfl rfl

end

end Brownfield.CS
