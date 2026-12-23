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

/-- Block 27 (for.end56): `*p` = 0 ends the name (28, then 31: the final zero at t ≤ p + 1 ≤ z + 1 < Lq); else (`*p` ≠ 0, so
  p < z) block 29: name.addr := p + 1 (its probe reads name[p]), back to the outer loop at block 4, the premise H4. -/
theorem d27 (rv : BitVec 32) (ln : BitVec 64) (t m p : Int) (b15 b31 : Bool) (g : Int → Int) (z : Int)
    (hzL : z < (Ln : Int)) (hz0 : BitVec.ofInt 8 (fn (name + z)) = 0) (hroom : z + 2 ≤ (Lq : Int)) (ht0 : 0 ≤ t)
    (htp : t ≤ p + 1) (hp : 0 ≤ p) (hpz : p ≤ z)
    (H4 : p < z → TC name q0 Ln Lq fn 4 rv ln t (p + 1) p b15 b31 g) :
    TC name q0 Ln Lq fn 27 rv ln t m p b15 b31 g := by
  have hpL : p < (Ln : Int) := by omega
  unfold TC; refine goC 27 rfl rfl rfl ?_; vrunV FatC_subst
  refine ite_cases rfl rfl (fun hc => ?_) (fun _ => ?_)
  · have hb : BitVec.ofInt 8 (fn (name + p)) ≠ 0 := not_dec_true hc
    have hpz' : p < z := by
      rcases Int.lt_or_eq_of_le hpz with h | h
      · exact h
      · exfalso; rw [h] at hb; exact hb hz0
    refine goC 29 rfl rfl rfl ?_; vrunV FatC_subst
    exact jC (H4 hpz') rfl rfl
  · exact jC (d28 name q0 Ln Lq fn _ _ _ _ _ _ _ g ht0 (by omega)) rfl rfl

/-- The COPY loop at block 19 (for.cond33), by strong induction on z − p: 0 ≤ p ≤ z, 0 ≤ t ≤ p + 1. `*p` ≠ 0 gives p < z,
  so the escape's lookahead name[p + 1] (block 23) is in the region, and the copy (block 25) stores at t ≤ z < Lq. Its exit
  (block 21 false: `*p` = 0 or '.') is the premise H27, at the same bounds. -/
theorem d19 (rv : BitVec 32) (ln : BitVec 64) (m : Int) (b15 : Bool) (hm : 0 ≤ m) (z : Int) (hzL : z < (Ln : Int))
    (hz0 : BitVec.ofInt 8 (fn (name + z)) = 0) (hroom : z + 2 ≤ (Lq : Int))
    (H27 : ∀ (t p : Int) (b31 : Bool) (g : Int → Int), 0 ≤ t → t ≤ p + 1 → m ≤ p → p ≤ z →
      TC name q0 Ln Lq fn 27 rv ln t m p b15 b31 g) :
    ∀ (k : Nat) (t p : Int) (b31 : Bool) (g : Int → Int), k = (z - p).toNat → m ≤ p → p ≤ z → 0 ≤ t → t ≤ p + 1 →
      TC name q0 Ln Lq fn 19 rv ln t m p b15 b31 g := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro t p b31 g hk hmp hpz ht0 htp
    have hp : 0 ≤ p := by omega
    have hpL : p < (Ln : Int) := by omega
    unfold TC; refine goC 19 rfl rfl rfl ?_; vrunV FatC_subst
    refine ite_cases rfl rfl (fun hc => ?_) (fun _ => ?_)
    · have hb : BitVec.ofInt 8 (fn (name + p)) ≠ 0 := sext8_ne (not_dec_true hc)
      have hpz' : p < z := by
        rcases Int.lt_or_eq_of_le hpz with h | h
        · exact h
        · exfalso; rw [h] at hb; exact hb hz0
      -- the copy and the advance, from block 25 with p' (p, or p + 1 after an escape), p' < z
      have H25 : ∀ (p' : Int) (b31' : Bool), p ≤ p' → p' < z → t ≤ p' + 1 →
          TC name q0 Ln Lq fn 25 rv ln t m p' b15 b31' g := fun p' b31' h1 h2 h3 => by
        have hp'L : p' < (Ln : Int) := by omega
        have htL : t < (Lq : Int) := by omega
        unfold TC; refine goC 25 rfl rfl rfl ?_; vrunV FatC_subst
        refine goC 26 rfl rfl rfl ?_; vrunV FatC_subst
        exact jC (ih _ (by omega) (t + 1) (p' + 1) _ _ rfl (by omega) (by omega) (by omega) (by omega)) rfl rfl
      refine goC 20 rfl rfl rfl ?_; vrunV FatC_subst
      refine goC 21 rfl rfl rfl ?_; vrunV FatC_subst
      refine ite_cases rfl rfl (fun _ => ?_) (fun _ => ?_)
      · refine goC 22 rfl rfl rfl ?_; vrunV FatC_subst
        refine ite_cases rfl rfl (fun _ => ?_) (fun _ => ?_)
        · refine goC 23 rfl rfl rfl ?_; vrunV FatC_subst
          refine ite_cases rfl rfl (fun hc1 => ?_) (fun _ => ?_)
          · have hb1 : BitVec.ofInt 8 (fn (name + (p + 1))) ≠ 0 := sext8_ne (not_dec_true hc1)
            have hp1z : p + 1 < z := by
              rcases Int.lt_or_eq_of_le (show p + 1 ≤ z by omega) with h | h
              · exact h
              · exfalso; rw [h] at hb1; exact hb1 hz0
            refine goC 24 rfl rfl rfl ?_; vrunV FatC_subst
            exact jC (H25 (p + 1) _ (by omega) hp1z (by omega)) rfl rfl
          · exact jC (H25 p _ (Int.le_refl p) hpz' htp) rfl rfl
        · exact jC (H25 p _ (Int.le_refl p) hpz' htp) rfl rfl
      · exact jC (H27 t p _ g ht0 htp hmp hpz) rfl rfl
    · refine goC 21 rfl rfl rfl ?_; vrunV FatC_subst
      exact jC (H27 t p _ g ht0 htp hmp hpz) rfl rfl

/-- Block 16 (for.end): `len > 63` returns -1 (block 17); else block 18 stores the length byte at t < Lq (its probe reads
  q0[t]) and enters the copy loop at (t + 1, p := m), the premise H19. -/
theorem d16 (rv : BitVec 32) (ln : BitVec 64) (t m p : Int) (b15 b31 : Bool) (g : Int → Int) (ht0 : 0 ≤ t)
    (htL : t < (Lq : Int)) (H19 : ∀ g' : Int → Int, TC name q0 Ln Lq fn 19 rv ln (t + 1) m m b15 b31 g') :
    TC name q0 Ln Lq fn 16 rv ln t m p b15 b31 g := by
  unfold TC; refine goC 16 rfl rfl rfl ?_; vrunV FatC_subst
  refine ite_cases rfl rfl (fun _ => ?_) (fun _ => ?_)
  · exact jC (d17 name q0 Ln Lq fn _ _ _ _ _ _ _ g) rfl rfl
  · clear htL; refine goC 18 rfl rfl rfl ?_; vrunV FatC_subst
    exact jC (H19 _) rfl rfl

/-- The COUNT loop at block 8 (for.cond), by strong induction on z − p: 0 ≤ p ≤ z; reads only, and len := len + 1 per byte
  (block 14, `bin add 64`: size_t never faults). `*p` ≠ 0 gives p < z for the escape's lookahead (block 12). Its exit (block
  10 false) is the premise H16. -/
theorem d8 (rv : BitVec 32) (t m : Int) (b31 : Bool) (g : Int → Int) (z : Int) (hzL : z < (Ln : Int))
    (hz0 : BitVec.ofInt 8 (fn (name + z)) = 0)
    (H16 : ∀ (ln : BitVec 64) (p : Int) (b15 : Bool), m ≤ p → p ≤ z → TC name q0 Ln Lq fn 16 rv ln t m p b15 b31 g) :
    ∀ (k : Nat) (ln : BitVec 64) (p : Int) (b15 : Bool), k = (z - p).toNat → 0 ≤ p → m ≤ p → p ≤ z →
      TC name q0 Ln Lq fn 8 rv ln t m p b15 b31 g := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro ln p b15 hk hp hmp hpz
    have hpL : p < (Ln : Int) := by omega
    unfold TC; refine goC 8 rfl rfl rfl ?_; vrunV FatC_subst
    refine ite_cases rfl rfl (fun hc => ?_) (fun _ => ?_)
    · have hb : BitVec.ofInt 8 (fn (name + p)) ≠ 0 := sext8_ne (not_dec_true hc)
      have hpz' : p < z := by
        rcases Int.lt_or_eq_of_le hpz with h | h
        · exact h
        · exfalso; rw [h] at hb; exact hb hz0
      -- the count and the advance, from block 14 with p' (p, or p + 1 after an escape), p' < z
      have H14 : ∀ (p' : Int) (b15' : Bool), p ≤ p' → p' < z → TC name q0 Ln Lq fn 14 rv ln t m p' b15' b31 g :=
        fun p' b15' h1 h2 => by
          have hp'L : p' < (Ln : Int) := by omega
          unfold TC; refine goC 14 rfl rfl rfl ?_; vrunV FatC_subst
          refine goC 15 rfl rfl rfl ?_; vrunV FatC_subst
          exact jC (ih _ (by omega) _ (p' + 1) _ rfl (by omega) (by omega) (by omega)) rfl rfl
      refine goC 9 rfl rfl rfl ?_; vrunV FatC_subst
      refine goC 10 rfl rfl rfl ?_; vrunV FatC_subst
      refine ite_cases rfl rfl (fun _ => ?_) (fun _ => ?_)
      · refine goC 11 rfl rfl rfl ?_; vrunV FatC_subst
        refine ite_cases rfl rfl (fun _ => ?_) (fun _ => ?_)
        · refine goC 12 rfl rfl rfl ?_; vrunV FatC_subst
          refine ite_cases rfl rfl (fun hc1 => ?_) (fun _ => ?_)
          · have hb1 : BitVec.ofInt 8 (fn (name + (p + 1))) ≠ 0 := sext8_ne (not_dec_true hc1)
            have hp1z : p + 1 < z := by
              rcases Int.lt_or_eq_of_le (show p + 1 ≤ z by omega) with h | h
              · exact h
              · exfalso; rw [h] at hb1; exact hb1 hz0
            refine goC 13 rfl rfl rfl ?_; vrunV FatC_subst
            exact jC (H14 (p + 1) _ (by omega) hp1z) rfl rfl
          · exact jC (H14 p _ (Int.le_refl p) hpz') rfl rfl
        · exact jC (H14 p _ (Int.le_refl p) hpz') rfl rfl
      · exact jC (H16 _ p _ hmp hpz) rfl rfl
    · refine goC 10 rfl rfl rfl ?_; vrunV FatC_subst
      exact jC (H16 _ p _ hmp hpz) rfl rfl

/-- The OUTER loop at block 4 (while.cond), by strong induction on z − m (m = name.addr's offset): 0 ≤ t ≤ m ≤ z. A label
  writes its length byte and at most as many bytes as it consumes, and consumes its dot, so t ≤ m holds again at m' = p + 1.
  `*name` = 0 ends at block 30 (then 31, the final zero at t ≤ z < Lq); `*name` = '.' returns -1 (block 6). -/
theorem d4 (rv : BitVec 32) (z : Int) (hzL : z < (Ln : Int)) (hz0 : BitVec.ofInt 8 (fn (name + z)) = 0)
    (hroom : z + 2 ≤ (Lq : Int)) :
    ∀ (k : Nat) (ln : BitVec 64) (t m p : Int) (b15 b31 : Bool) (g : Int → Int), k = (z - m).toNat → 0 ≤ t → t ≤ m →
      m ≤ z → TC name q0 Ln Lq fn 4 rv ln t m p b15 b31 g := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro ln t m p b15 b31 g hk ht0 htm hmz
    have hm : 0 ≤ m := by omega
    have hmL : m < (Ln : Int) := by omega
    have htL : t < (Lq : Int) := by omega
    unfold TC; refine goC 4 rfl rfl rfl ?_; vrunV FatC_subst
    refine ite_cases rfl rfl (fun _ => ?_) (fun _ => ?_)
    · refine goC 5 rfl rfl rfl ?_; vrunV FatC_subst
      refine ite_cases rfl rfl (fun _ => ?_) (fun _ => ?_)
      · exact jC (d6 name q0 Ln Lq fn _ _ _ _ _ _ _ g) rfl rfl
      · refine goC 7 rfl rfl rfl ?_; vrunV FatC_subst
        exact jC (d8 name q0 Ln Lq fn rv t m b31 g z hzL hz0
          (fun ln' p' b15' hmp' hpz' => d16 name q0 Ln Lq fn rv ln' t m p' b15' b31 g ht0 htL
            (fun g' => d19 name q0 Ln Lq fn rv ln' m b15' hm z hzL hz0 hroom
              (fun t'' p'' b31'' g'' h0'' htp'' hmp'' hpz'' =>
                d27 name q0 Ln Lq fn rv ln' t'' m p'' b15' b31'' g'' z hzL hz0 hroom h0'' htp'' (by omega) hpz''
                  (fun hlt => ih _ (by omega) ln' t'' (p'' + 1) p'' b15' b31'' g'' rfl h0'' htp'' (by omega)))
              _ (t + 1) m b31 g' rfl (Int.le_refl m) hmz (by omega) (by omega)))
          _ _ m b15 rfl hm (Int.le_refl m) hmz) rfl rfl
    · exact jC (d30 name q0 Ln Lq fn _ _ _ _ _ _ _ g ht0 htL) rfl rfl

/-- Blocks 0–3, D4 (`strcmp(name, ".") == 0`): `name[0] = '.'` (so name[0] ≠ 0 and 1 ≤ z) reads name[1]; when it is 0, block 2
  moves name.addr to 1 (its probe reads name[0]). Then the outer loop at t = 0, m ∈ {0, 1} ≤ z. -/
theorem d0 (z : Int) (hz : 0 ≤ z) (hzL : z < (Ln : Int)) (hz0 : BitVec.ofInt 8 (fn (name + z)) = 0)
    (hroom : z + 2 ≤ (Lq : Int)) (rv : BitVec 32) (ln : BitVec 64) (g : Int → Int) :
    TC name q0 Ln Lq fn 0 rv ln 0 0 0 false false g := by
  have h0L : (0 : Int) < Ln := by omega
  unfold TC; refine goC 0 rfl rfl rfl ?_; vrunV FatC_subst
  refine ite_cases rfl rfl (fun hc => ?_) (fun _ => ?_)
  · have hz1 : 1 ≤ z := by
      rcases Int.lt_or_eq_of_le hz with h | h
      · omega
      · exfalso; subst h; simp at hz0
        have h8 : BitVec.ofInt Width.w8.n (fn (name + (0 + 0))) = 0 := by rw [Int.add_zero, Int.add_zero]; exact hz0
        rw [h8] at hc; exact absurd hc (by decide)
    have h1L : (1 : Int) < Ln := by omega
    refine goC 1 rfl rfl rfl ?_; vrunV FatC_subst
    refine ite_cases rfl rfl (fun _ => ?_) (fun _ => ?_)
    · refine goC 2 rfl rfl rfl ?_; vrunV FatC_subst
      refine goC 3 rfl rfl rfl ?_; vrunV FatC_subst
      exact jC (d4 name q0 Ln Lq fn _ z hzL hz0 hroom _ _ 0 1 0 false false g rfl (Int.le_refl 0) (by omega) hz1) rfl rfl
    · refine goC 3 rfl rfl rfl ?_; vrunV FatC_subst
      exact jC (d4 name q0 Ln Lq fn _ z hzL hz0 hroom _ _ 0 0 0 false false g rfl (Int.le_refl 0) (Int.le_refl 0) hz)
        rfl rfl
  · refine goC 3 rfl rfl rfl ?_; vrunV FatC_subst
    exact jC (d4 name q0 Ln Lq fn _ z hzL hz0 hroom _ _ 0 0 0 false false g rfl (Int.le_refl 0) (Int.le_refl 0) hz)
      rfl rfl

end

/-- The lifted program: T's term for `cares_encode_fixed(q0, name)`. -/
def eCaresFixed (q0 name : Int) : Tm₂ := raiseT (tl_cares_encode_fixed_mc q0 name)

/-- The entry with the dispatcher's fix atom FOLDED as `FatC` (spliced by tools/splice_entry.py, never typed). -/
theorem eCaresFixed_eq (q0 name : Int) : eCaresFixed q0 name =
    .app FatC (.pair (.const (.int 0)) (.pair (.const (.bits .w32 (BitVec.ofNat Width.w32.n 0))) (.pair (.const (.bits .w64 (BitVec.ofNat Width.w64.n 0))) (.pair (.const (.int 0)) (.pair (.const (.int 0)) (.pair (.const (.int 0)) (.pair (.const (.cap q0)) (.pair (.const (.cap name)) (.pair (.const (.bool false)) (.pair (.const (.bool false)) (.const (.int 0)))))))))))) := rfl

/-- CS1: p2's writer, c-ares 1.12.0's (its own `size_t len`), is memory-safe at L2 over T's `--movechk` term. From a zero of
  name at ANY z inside its region (not necessarily the first) and a room of at least z + 2 bytes, no run faults, every stored
  pointer stays in its region (one past the end included), and every finishing run leaves name unchanged and q0 holding
  something. At z = the first zero this is p2's sizing, strlen + 2, exactly. No 2^31 bound and no first-zero hypothesis. -/
theorem cares_fixed_safe (q0 name z : Int) (Lq Ln : Nat) (fq fn : Int → Int)
    (hz0 : 0 ≤ z) (hzL : z < (Ln : Int))
    (hzero : BitVec.ofInt 8 (fn (name + z)) = 0)
    (hroom : z + 2 ≤ (Lq : Int)) :
    Triple (RegionAt name Ln fn ∗ RegionAt q0 Lq fq) (eCaresFixed q0 name) (PostU name q0 Ln Lq fn) := by
  rw [eCaresFixed_eq]
  exact jC (d0 name q0 Ln Lq fn z hz0 hzL hzero hroom _ _ fq) rfl rfl

end Brownfield.CS

#print axioms Brownfield.CS.d4
#print axioms Brownfield.CS.cares_fixed_safe
