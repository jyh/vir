/-
  STATUS-vir row 548 (PREDICTIONS-SUDO-D6-SAFE, 11aa951): D6, sudo's unescape loop as FIXED in 1.9.5p2 (CVE-2021-3156) over k
  arguments packed back to back in ONE from region, is memory-safe at L2 over T's UNMODIFIED --movechk term
  (TL_unesc_packed_fixed_mc.lean, generated). Three hypotheses: size's size_t reading fits user_args (stage 1's); k ≠ 0 (sudo's
  NewArgc > 1; with k = 0, for.end's `*--to` writes user_args[−1]); and from holds k zero bytes at increasing offsets (Args). NO
  sizing equation. The inner loop is stage 1's, re-proved over D6's block numbers with `o ≤ z` against the current argument's
  zero z. The outer loop runs by induction on k.addr's value.
-/
import Brownfield.GreenUnesc1
import Brownfield.GreenStrlcpyV2
import Brownfield.TL_unesc_packed_fixed_mc

namespace Brownfield.SD
open VIRC VIRL1 VIRL2
open Brownfield.SL (sext8_ne not_dec_true not_dec_false post_ex)
open Brownfield.SU (PostU bv room_lt)

def DlD : Tm₂ := raiseT tl_unesc_packed_fixed_mc_body
def FatD : Atom₂ := .fix tunit tunit DlD

/-- T's dispatcher for unescape_packed (fixed) is a `chain` of 18 tested blocks and a default (kernel-checked, every tag). -/
theorem sd_chain : tl_unesc_packed_fixed_mc_body =
    chain 0 (splitN 64 tl_unesc_packed_fixed_mc_body).1 (splitN 64 tl_unesc_packed_fixed_mc_body).2 := rfl
example : (splitN 64 tl_unesc_packed_fixed_mc_body).1.length = 18 := rfl

/-- Block 18, `return`, is the chain's default (spliced by tools/splice_default.py, never typed): the null flag is index 10. -/
def dRet : Code := (.ite (.fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.var 0)))))))))))) (.ret (.pair (.const (.bool false)) (.const (.int 0)))) (.ret (.pair (.const (.bool true)) (.fst (.snd (.snd (.snd (.snd (.snd (.snd (.snd (.var 0))))))))))))
theorem sd_default : (splitN 64 tl_unesc_packed_fixed_mc_body).2 = dRet := rfl

theorem FatD_subst (k : Nat) (v : Atom₂) : Atom.subst FatD k v = FatD :=
  Atom.subst_wfB FatD v (n := 0) rfl (Nat.zero_le k)

/-- T's state: the tag, then [size, k, size.addr, k.addr] as `bits 64`, the offsets of to, from.addr and retval, user_args's and
  from's capabilities, and retval's null flag. -/
def sD (n : Nat) (sz kk sa ka : BitVec 64) (t o r u f : Int) (fl : Bool) : Atom₂ :=
  .pair (.const (.int n)) (.pair (bv sz) (.pair (bv kk) (.pair (bv sa) (.pair (bv ka) (.pair (.const (.int t))
    (.pair (.const (.int o)) (.pair (.const (.int r)) (.pair (.const (.cap u)) (.pair (.const (.cap f))
      (.pair (.const (.bool fl)) (.const (.int 0))))))))))))

/-- The triple from block n's entry, with user_args's contents g. -/
def TD (fr ua : Int) (Lf Lu : Nat) (ff : Int → Int) (n : Nat) (sz kk sa ka : BitVec 64) (t o r : Int) (fl : Bool)
    (g : Int → Int) : Prop :=
  Triple (RegionAt fr Lf ff ∗ RegionAt ua Lu g) (.app FatD (sD n sz kk sa ka t o r ua fr fl)) (PostU fr ua Lf Lu ff)

theorem goD {P : Assn} {Q : Atom₂ → Assn} {a v : Atom₂} {c : Code} (t : Nat) (ha : Atom.eval a = some v)
    (hv : Atom.eval (.fst (Atom.subst v 0 FatD)) = some (.const (.int t)))
    (hb : (splitN 64 tl_unesc_packed_fixed_mc_body).1[t]? = some c)
    (h : Triple P (((raiseT c).subst 0 v).subst 0 FatD) Q) : Triple P (.app FatD a) Q :=
  enter t sd_chain ha hv hb h

theorem goRD {P : Assn} {Q : Atom₂ → Assn} {a v : Atom₂} (ha : Atom.eval a = some v)
    (hv : Atom.eval (.fst (Atom.subst v 0 FatD)) = some (.const (.int 18)))
    (h : Triple P (((raiseT dRet).subst 0 v).subst 0 FatD) Q) : Triple P (.app FatD a) Q := by
  rw [← sd_default] at h
  exact enter_default 18 sd_chain ha hv rfl h

theorem jD {P : Assn} {Q : Atom₂ → Assn} {a a' v : Atom₂} (h : Triple P (.app FatD a') Q)
    (ha : Atom.eval a = some v) (ha' : Atom.eval a' = some v) : Triple P (.app FatD a) Q :=
  jump_congr h ha ha'

/-- from holds n zero bytes at increasing offsets from o: n NUL-terminated arguments back to back, inside from's region. -/
def Args (fr : Int) (Lf : Nat) (ff : Int → Int) : Int → Nat → Prop
  | _, 0 => True
  | o, n + 1 => ∃ z : Int, o ≤ z ∧ z < (Lf : Int) ∧ BitVec.ofInt 8 (ff (fr + z)) = 0 ∧ Args fr Lf ff (z + 1) n

/-- Helper 1 of 2: Args is monotone in its start offset. -/
theorem args_mono {fr : Int} {Lf : Nat} {ff : Int → Int} {o o' : Int} (h : o' ≤ o) :
    ∀ {n : Nat}, Args fr Lf ff o n → Args fr Lf ff o' n := by
  intro n hn
  cases n with
  | zero => trivial
  | succ n =>
    obtain ⟨z, hz, hzL, hz0, ht⟩ := hn
    exact ⟨z, by omega, hzL, hz0, ht⟩

/-- Helper 2 of 2: k.addr's decrement, `+ 0xFFFF_FFFF_FFFF_FFFF`, is exact when k.addr ≠ 0. -/
theorem dec_toNat {x : BitVec 64} (h : x ≠ 0) :
    (x + BitVec.ofNat 64 18446744073709551615).toNat = x.toNat - 1 := by
  have h1 : x.toNat ≠ 0 := fun h0 => h (BitVec.eq_of_toNat_eq (by rw [h0]; rfl))
  have hlt := x.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at hlt ⊢
  omega

section
variable (fr ua : Int) (Lf Lu : Nat) (ff : Int → Int)

/-- Block 18: the nullable `ret`, both arms into PostU. -/
theorem d18 (sz kk sa ka : BitVec 64) (t o r : Int) (fl : Bool) (g : Int → Int) :
    TD fr ua Lf Lu ff 18 sz kk sa ka t o r fl g := by
  unfold TD; refine goRD rfl rfl ?_; unfold dRet
  cases fl
  · vrunV FatD_subst; exact ret_rule' rfl (fun _ h => post_ex h)
  · vrunV FatD_subst; exact ret_rule' rfl (fun _ h => post_ex h)

/-- Blocks 11 and 14: `return NULL;` sets the flag, then block 18. -/
theorem d11 (sz kk sa ka : BitVec 64) (t o r : Int) (fl : Bool) (g : Int → Int) :
    TD fr ua Lf Lu ff 11 sz kk sa ka t o r fl g := by
  unfold TD; refine goD 11 rfl rfl rfl ?_; vrunV FatD_subst
  exact jD (d18 fr ua Lf Lu ff _ _ _ _ _ _ _ _ g) rfl rfl

theorem d14 (sz kk sa ka : BitVec 64) (t o r : Int) (fl : Bool) (g : Int → Int) :
    TD fr ua Lf Lu ff 14 sz kk sa ka t o r fl g := by
  unfold TD; refine goD 14 rfl rfl rfl ?_; vrunV FatD_subst
  exact jD (d18 fr ua Lf Lu ff _ _ _ _ _ _ _ _ g) rfl rfl

/-- Block 17 (for.end): `*--to = '\0'` at t − 1 (its probe at t − 2 only when t ≠ 1), retval := user_args, then block 18. -/
theorem d17 (sz kk sa ka : BitVec 64) (hsz : sa.toNat ≤ Lu) (t o r : Int) (fl : Bool) (g : Int → Int) (h1 : 1 ≤ t)
    (ht : t ≤ sa.toNat) : TD fr ua Lf Lu ff 17 sz kk sa ka t o r fl g := by
  unfold TD; refine goD 17 rfl rfl rfl ?_
  by_cases ht1 : t = 1
  · subst ht1; vrunV FatD_subst
    exact jD (d18 fr ua Lf Lu ff _ _ _ _ _ _ _ _ _) rfl rfl
  · vrunV FatD_subst
    exact jD (d18 fr ua Lf Lu ff _ _ _ _ _ _ _ _ _) rfl rfl

/-- Block 13 (while.end): the second room check; NULL (14), or `*to++ = ' '` (15) at t < D ≤ Lu, then for.inc (16): k.addr − 1
  and `from++` over the argument's NUL (its probe reads from[o]), back to block 1, the premise H1. -/
theorem d13 (sz kk sa ka : BitVec 64) (hsz : sa.toNat ≤ Lu) (t o r : Int) (fl : Bool) (g : Int → Int) (h0 : 0 ≤ t)
    (ht : t ≤ sa.toNat) (ho : 0 ≤ o) (hoL : o < Lf)
    (H1 : t < sa.toNat → ∀ g' : Int → Int,
      TD fr ua Lf Lu ff 1 sz kk sa (ka + BitVec.ofNat 64 18446744073709551615) (t + 1) (o + 1) r fl g') :
    TD fr ua Lf Lu ff 13 sz kk sa ka t o r fl g := by
  unfold TD; refine goD 13 rfl rfl rfl ?_; vrunV FatD_subst
  refine ite_cases rfl rfl (fun _ => ?_) (fun hc => ?_)
  · exact jD (d14 fr ua Lf Lu ff _ _ _ _ _ _ _ _ g) rfl rfl
  · have htl : t < sa.toNat := room_lt h0 ht hc
    refine goD 15 rfl rfl rfl ?_; vrunV FatD_subst
    refine goD 16 rfl rfl rfl ?_; vrunV FatD_subst
    exact jD (H1 htl _) rfl rfl

/-- Block 10 (if.end), the join of the six paths: the first room check; NULL (11), or the copy (12) and back to block 3 at
  (t + 1, o + 1), the premise H3 (the inner loop's induction hypothesis, given t < D). -/
theorem d10 (sz kk sa ka : BitVec 64) (hsz : sa.toNat ≤ Lu) (t o r : Int) (fl : Bool) (g : Int → Int) (h0 : 0 ≤ t)
    (ht : t ≤ sa.toNat) (ho : 0 ≤ o) (hoL : o < Lf)
    (H3 : t < sa.toNat → ∀ g' : Int → Int, TD fr ua Lf Lu ff 3 sz kk sa ka (t + 1) (o + 1) r fl g') :
    TD fr ua Lf Lu ff 10 sz kk sa ka t o r fl g := by
  unfold TD; refine goD 10 rfl rfl rfl ?_; vrunV FatD_subst
  refine ite_cases rfl rfl (fun _ => ?_) (fun hc => ?_)
  · exact jD (d11 fr ua Lf Lu ff _ _ _ _ _ _ _ _ g) rfl rfl
  · have htl : t < sa.toNat := room_lt h0 ht hc
    refine goD 12 rfl rfl rfl ?_; vrunV FatD_subst
    exact jD (H3 htl _) rfl rfl

/-- Block 9 (if.then): `from++` past the backslash (its probe reads from[o]), then block 10 at o + 1. -/
theorem d9 (sz kk sa ka : BitVec 64) (t o r : Int) (fl : Bool) (g : Int → Int) (ho : 0 ≤ o) (hoL : o < Lf)
    (H : TD fr ua Lf Lu ff 10 sz kk sa ka t (o + 1) r fl g) : TD fr ua Lf Lu ff 9 sz kk sa ka t o r fl g := by
  unfold TD; refine goD 9 rfl rfl rfl ?_; vrunV FatD_subst
  exact jD H rfl rfl

/-- The INNER loop at block 3 (while.cond): stage 1's u1 over D6's blocks, by strong induction on z − o, z the current
  argument's zero (from Args); 0 ≤ o ≤ z, 0 ≤ t ≤ D. Its exit (`*from` = 0) is the premise H13, at o ≤ z. -/
theorem d3 (sz kk sa ka : BitVec 64) (hsz : sa.toNat ≤ Lu) (z : Int) (hzL : z < (Lf : Int))
    (hz0 : BitVec.ofInt 8 (ff (fr + z)) = 0) (r : Int) (fl : Bool)
    (H13 : ∀ (t o : Int) (g : Int → Int), 0 ≤ t → t ≤ sa.toNat → 0 ≤ o → o ≤ z →
      TD fr ua Lf Lu ff 13 sz kk sa ka t o r fl g) :
    ∀ (m : Nat) (t o : Int) (g : Int → Int), m = (z - o).toNat → 0 ≤ o → o ≤ z → 0 ≤ t → t ≤ sa.toNat →
      TD fr ua Lf Lu ff 3 sz kk sa ka t o r fl g := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro t o g hm ho hoz ht0 htD
    have hoL : o < Lf := by omega
    unfold TD; refine goD 3 rfl rfl rfl ?_; vrunV FatD_subst
    refine ite_cases rfl rfl (fun hc => ?_) (fun _ => ?_)
    · have hb : BitVec.ofInt 8 (ff (fr + o)) ≠ 0 := not_dec_true hc
      have hok : o < z := by
        rcases Int.lt_or_eq_of_le hoz with h | h
        · exact h
        · exfalso; rw [h] at hb; exact hb hz0
      have hoL1 : o + 1 < Lf := by omega
      -- every arrival at block 10 with from at o
      have H10o : ∀ g', TD fr ua Lf Lu ff 10 sz kk sa ka t o r fl g' := fun g' =>
        d10 fr ua Lf Lu ff sz kk sa ka hsz t o r fl g' ht0 htD ho hoL
          (fun htl g'' => ih _ (by omega) (t + 1) (o + 1) g'' rfl (by omega) (by omega) (by omega) (by omega))
      refine goD 4 rfl rfl rfl ?_; vrunV FatD_subst
      refine ite_cases rfl rfl (fun _ => ?_) (fun _ => ?_)
      · refine goD 5 rfl rfl rfl ?_; vrunV FatD_subst
        refine ite_cases rfl rfl (fun hc1 => ?_) (fun _ => ?_)
        · have hb1 : BitVec.ofInt 8 (ff (fr + (o + 1))) ≠ 0 := sext8_ne (not_dec_true hc1)
          have hok1 : o + 1 < z := by
            rcases Int.lt_or_eq_of_le (show o + 1 ≤ z by omega) with h | h
            · exact h
            · exfalso; rw [h] at hb1; exact hb1 hz0
          -- the skip: block 9, then block 10 with from at o + 1
          have H9 : TD fr ua Lf Lu ff 9 sz kk sa ka t o r fl g := d9 fr ua Lf Lu ff sz kk sa ka t o r fl g ho hoL
            (d10 fr ua Lf Lu ff sz kk sa ka hsz t (o + 1) r fl g ht0 htD (by omega) hoL1
              (fun htl g'' => ih _ (by omega) (t + 1) (o + 1 + 1) g'' rfl (by omega) (by omega) (by omega) (by omega)))
          refine goD 6 rfl rfl rfl ?_; vrunV FatD_subst
          refine ite_cases rfl rfl (fun _ => ?_) (fun _ => ?_)
          · exact jD (H10o g) rfl rfl
          · refine goD 7 rfl rfl rfl ?_; vrunV FatD_subst
            refine ite_cases rfl rfl (fun _ => ?_) (fun _ => ?_)
            · refine goD 8 rfl rfl rfl ?_; vrunV FatD_subst
              refine ite_cases rfl rfl (fun _ => ?_) (fun _ => ?_)
              · exact jD (H10o g) rfl rfl
              · exact jD H9 rfl rfl
            · exact jD H9 rfl rfl
        · exact jD (H10o g) rfl rfl
      · exact jD (H10o g) rfl rfl
    · exact jD (H13 t o g ht0 htD ho hoz) rfl rfl

/-- The OUTER loop at block 1 (for.cond), by induction on j, k.addr's value: 0 ≤ o, from holds j more arguments from o (Args),
  0 ≤ t ≤ D, and t ≥ 1 once j = 0 (the conjunct stage 1 does not carry; block 17's `*--to` needs it). -/
theorem d1 (sz kk sa : BitVec 64) (hsz : sa.toNat ≤ Lu) (r : Int) (fl : Bool) :
    ∀ (j : Nat) (ka : BitVec 64) (t o : Int) (g : Int → Int), ka.toNat = j → 0 ≤ o → Args fr Lf ff o j → 0 ≤ t →
      t ≤ sa.toNat → (j = 0 → 1 ≤ t) → TD fr ua Lf Lu ff 1 sz kk sa ka t o r fl g := by
  intro j
  induction j with
  | zero =>
    intro ka t o g hj ho _ ht0 htD h1
    unfold TD; refine goD 1 rfl rfl rfl ?_; vrunV FatD_subst
    refine ite_cases rfl rfl (fun hc => ?_) (fun _ => ?_)
    · exact absurd (show ka = (0 : BitVec 64) from BitVec.eq_of_toNat_eq (by rw [hj]; rfl)) (not_dec_true hc)
    · exact jD (d17 fr ua Lf Lu ff _ _ _ _ hsz t o r fl g (h1 rfl) htD) rfl rfl
  | succ n ih =>
    intro ka t o g hj ho ha ht0 htD _
    obtain ⟨z, hoz, hzL, hz0, hrest⟩ := ha
    unfold TD; refine goD 1 rfl rfl rfl ?_; vrunV FatD_subst
    refine ite_cases rfl rfl (fun hc => ?_) (fun hc => ?_)
    · have hk : ka ≠ 0 := not_dec_true hc
      refine goD 2 rfl rfl rfl ?_; vrunV FatD_subst
      exact jD (d3 fr ua Lf Lu ff sz kk sa ka hsz z hzL hz0 r fl
        (fun t' o' g' h0' ht' ho' hoz' => d13 fr ua Lf Lu ff sz kk sa ka hsz t' o' r fl g' h0' ht' ho' (by omega)
          (fun htl g'' => ih _ (t' + 1) (o' + 1) g'' (by rw [dec_toNat hk]; omega) (by omega)
            (args_mono (by omega) hrest) (by omega) (by omega) (fun _ => by omega)))
        _ t o g rfl ho hoz ht0 htD) rfl rfl
    · have hk0 : ka = 0 := not_dec_false hc
      rw [hk0] at hj; simp at hj

/-- Block 0: size.addr := size, k.addr := k, to := user_args (offset 0), from.addr := from (offset 0), then the outer loop. -/
theorem d0 (sa ka : BitVec 64) (size k : Int) (hsz : (BitVec.ofInt 64 size).toNat ≤ Lu) (hk : BitVec.ofInt 64 k ≠ 0)
    (hargs : Args fr Lf ff 0 (BitVec.ofInt 64 k).toNat) (t o r : Int) (fl : Bool) (g : Int → Int) :
    TD fr ua Lf Lu ff 0 (BitVec.ofInt 64 size) (BitVec.ofInt 64 k) sa ka t o r fl g := by
  unfold TD; refine goD 0 rfl rfl rfl ?_; vrunV FatD_subst
  exact jD (d1 fr ua Lf Lu ff (BitVec.ofInt 64 size) (BitVec.ofInt 64 k) (BitVec.ofInt 64 size) hsz 0 false _
    (BitVec.ofInt 64 k) 0 0 g rfl (Int.le_refl 0) hargs (Int.le_refl 0) (by omega)
    (fun h => absurd (show BitVec.ofInt 64 k = 0 from BitVec.eq_of_toNat_eq (by rw [h]; rfl)) hk)) rfl rfl

end

/-- The lifted program: T's term for `unescape_packed(user_args, size, from, k)` (fixed). -/
def eUnescPacked (ua size fr k : Int) : Tm₂ := raiseT (tl_unesc_packed_fixed_mc ua size fr k)

/-- The entry with the dispatcher's fix atom FOLDED as `FatD` (spliced by tools/splice_entry.py, never typed). -/
theorem eUnescPacked_eq (ua size fr k : Int) : eUnescPacked ua size fr k =
    .letOp (.m (.ofInt .w64)) [(.const (.int size))] tunit (.letOp (.m (.ofInt .w64)) [(.const (.int k))] tunit (.app FatD (.pair (.const (.int 0)) (.pair (.var 1) (.pair (.var 0) (.pair (.const (.bits .w64 (BitVec.ofNat Width.w64.n 0))) (.pair (.const (.bits .w64 (BitVec.ofNat Width.w64.n 0))) (.pair (.const (.int 0)) (.pair (.const (.int 0)) (.pair (.const (.int 0)) (.pair (.const (.cap ua)) (.pair (.const (.cap fr)) (.pair (.const (.bool false)) (.const (.int 0))))))))))))))) := rfl

/-- SD1: D6, the FIXED unescape loop over k ≠ 0 arguments packed in one from region, is memory-safe at L2 over T's `--movechk`
  term. From from's region (holding k zero bytes at increasing offsets, in the term's own reading) and user_args's (at least
  size's size_t reading of cells), no run faults, every stored pointer stays in its region (one past the end included), and
  every finishing run leaves from unchanged and user_args holding something. No sizing equation. -/
theorem unesc_packed_safe (ua fr size k : Int) (Lu Lf : Nat) (fu ff : Int → Int)
    (hsz : (BitVec.ofInt 64 size).toNat ≤ Lu)
    (hk : BitVec.ofInt 64 k ≠ 0)
    (hargs : Args fr Lf ff 0 (BitVec.ofInt 64 k).toNat) :
    Triple (RegionAt fr Lf ff ∗ RegionAt ua Lu fu) (eUnescPacked ua size fr k) (PostU fr ua Lf Lu ff) := by
  rw [eUnescPacked_eq]
  vrunV FatD_subst
  exact jD (d0 fr ua Lf Lu ff _ _ size k hsz hk hargs _ _ _ _ fu) rfl rfl

end Brownfield.SD

#print axioms Brownfield.SD.d1
#print axioms Brownfield.SD.unesc_packed_safe
