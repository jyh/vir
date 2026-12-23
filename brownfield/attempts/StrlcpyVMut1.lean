/-
  STATUS-vir row 540 stage V1 (PREDICTIONS-STRLCPY-VALUE-1): strlcpy's copy loop WITH dst's contents, over T's --movechk term.
  The safety files are not edited. The loop's invariant is row 537's plus `g = cpyAt … o` (the first o cells hold src's bytes as
  the term stores them, `toIntU 8 ∘ ofInt 8`; fd beyond). Block 8's value triple is a premise (`H8V`), handed `At8V`: the count's
  end (as row 537, with g), or the copied zero (o = L + 1, L the least zero). The post's result R and dst h stay parameters here.
-/
import Brownfield.GreenStrlcpy2

namespace Brownfield.SL
open VIRC VIRL1 VIRL2

/-- The value post: the result is R, src unchanged, dst holds h. -/
def PostV (s d : Int) (Ls Ld : Nat) (fs : Int → Int) (R : BitVec 64) (h : Int → Int) : Atom₂ → Assn :=
  fun r σ => r = bv R ∧ (RegionAt s Ls fs ∗ RegionAt d Ld h) σ

/-- The value triple from block k's entry, with dst's contents g. -/
def TV (s d : Int) (Ls Ld : Nat) (fs : Int → Int) (R : BitVec 64) (h : Int → Int) (k : Nat) (ds da nl : BitVec 64)
    (os o1 o2 : Int) (g : Int → Int) : Prop :=
  Triple (RegionAt s Ls fs ∗ RegionAt d Ld g) (.app FatS (sS k ds da nl os o1 o2 d s)) (PostV s d Ls Ld fs R h)

/-- dst after o trips: the first o cells hold src's bytes as the term stores them; fd beyond. -/
def cpyAt (d s : Int) (fs fd : Int → Int) (o : Int) : Int → Int :=
  fun a => if d ≤ a ∧ a ≤ d + o then ((BitVec.ofInt 8 (fs (s + (a - d)))).toNat : Int) else fd a

theorem cpyAt_zero (d s : Int) (fs fd : Int → Int) : cpyAt d s fs fd 0 = fd := by
  funext a; simp only [cpyAt]; rw [if_neg (by omega)]

/-- SV2: one trip's store extends the copy by one cell. -/
theorem cpyAt_succ (d s : Int) (fs fd : Int → Int) (o : Int) (ho : 0 ≤ o) :
    Function.update (cpyAt d s fs fd o) (d + o) ((BitVec.ofInt 8 (fs (s + o))).toNat : Int) = cpyAt d s fs fd (o + 1) := by
  funext a
  by_cases ha : a = d + o
  · subst ha
    have he : d + o - d = o := by omega
    simp only [Function.update_self, cpyAt, he]
    rw [if_pos (by omega)]
  · rw [Function.update_of_ne ha]
    simp only [cpyAt]
    by_cases h1 : d ≤ a ∧ a < d + o
    · rw [if_pos h1, if_pos (by omega)]
    · rw [if_neg h1, if_neg (by omega)]

/-- SV3: the copy loop's test read back: a zero `sext i8 → i32` came from a zero byte. -/
theorem sext8_eq {x : BitVec 8} (h : BitVec.signExtend 32 x = 0#32) : x = 0 := by
  have h1 : (BitVec.signExtend 32 x).toInt = x.toInt := BitVec.toInt_signExtend_of_le (by decide)
  have h0 : (0#32 : BitVec 32).toInt = 0 := by decide
  have h0' : (0 : BitVec 8).toInt = 0 := by decide
  rw [h, h0] at h1
  exact BitVec.toInt_inj.mp (by rw [← h1, h0'])

/-- What V1 hands block 8: the count's end (as row 537's At8, with g), or the copied zero at the least zero L. -/
def At8V (s d : Int) (Ls : Nat) (fs fd : Int → Int) (L : Int) (ds nl : BitVec 64) (o : Int) (g : Int → Int) : Prop :=
  (nl.toNat = 0 ∧ 0 ≤ o ∧ (o + 1 = ds.toNat ∨ (o = 0 ∧ ds.toNat = 0)) ∧ NoZ s fs o ∧ g = cpyAt d s fs fd o) ∨
    (nl.toNat ≠ 0 ∧ o = L + 1 ∧ L + 1 < ds.toNat ∧ g = cpyAt d s fs fd (L + 1))

/-- Block 8's value triple from every state V1 can hand it: V1's one premise. -/
def H8V (s d : Int) (Ls Ld : Nat) (fs fd : Int → Int) (L : Int) (R : BitVec 64) (h : Int → Int) (ds : BitVec 64) : Prop :=
  ∀ (nl : BitVec 64) (o : Int) (g : Int → Int), At8V s d Ls fs fd L ds nl o g → TV s d Ls Ld fs R h 8 ds ds nl 0 o o g

section
variable (s d : Int) (Ls Ld : Nat) (fs fd : Int → Int) (L : Int) (R : BitVec 64) (h : Int → Int)

/-- SV1: the copy loop with dst's contents, by induction on nleft. The copied zero is at o = L, from NoZ o, NoZ L and both zeros. -/
theorem s2V (hL0 : 0 ≤ L) (hLL : L < (Ls : Int)) (hLz : BitVec.ofInt 8 (fs (s + L)) = 0) (hLn : NoZ s fs L)
    (ds : BitVec 64) (hdsL : ds.toNat ≤ Ld) (H8 : H8V s d Ls Ld fs fd L R h ds) :
    ∀ (k : Nat) (nl : BitVec 64) (o : Int) (g : Int → Int), k + 1 = nl.toNat → o + nl.toNat = ds.toNat → 0 ≤ o →
      NoZ s fs o → g = cpyAt d s fs fd o → TV s d Ls Ld fs R h 2 ds ds nl 0 o o g := by
  intro k
  induction k with
  | zero =>
    intro nl o g hk hinv ho hz hg
    unfold TV; refine goS 2 rfl rfl rfl ?_; vrunV FatS_subst
    refine goS 6 rfl rfl rfl ?_; vrunV FatS_subst
    refine goS 7 rfl rfl rfl ?_; vrunV FatS_subst
    refine jS (H8 _ _ _ ?_) rfl rfl
    unfold At8V
    refine Or.inl ⟨?_, ho, Or.inl ?_, hz, hg⟩
    · show (nl + 18446744073709551615#64).toNat = 0
      rw [toNat_dec64 nl (by omega)]; omega
    · omega
  | succ k ih =>
    intro nl o g hk hinv ho hz hg
    have hoLs : o < Ls := noz_lt ⟨L, hL0, hLL, hLz⟩ hz
    unfold TV; refine goS 2 rfl rfl rfl ?_; vrunV FatS_subst
    refine goS 3 rfl rfl rfl ?_; vrunV FatS_subst
    refine ite_cases rfl rfl (fun hc => ?_) (fun hc => ?_)
    · have hb0 : BitVec.ofInt 8 (fs (s + o)) = 0 := sext8_eq (of_decide_eq_true hc)
      have hoL : o = L := by
        by_cases h1 : o < L
        · exact absurd hb0 (hLn o ho h1)
        · by_cases h2 : L < o
          · exact absurd hLz (hz L hL0 h2)
          · omega
      refine goS 4 rfl rfl rfl ?_; vrunV FatS_subst
      refine goS 7 rfl rfl rfl ?_; vrunV FatS_subst
      refine jS (H8 _ _ _ ?_) rfl rfl
      unfold At8V
      refine Or.inr ⟨?_, by omega, by omega, ?_⟩
      · show (nl + 18446744073709551615#64).toNat ≠ 0
        rw [toNat_dec64 nl (by omega)]; omega
      · show Function.update g (d + o) ((BitVec.ofInt 8 (fs (s + o))).toNat : Int) = cpyAt d s fs fd (L + 1)
        rw [hg, cpyAt_succ d s fs fd o ho, hoL]
    · have hb : BitVec.ofInt 8 (fs (s + o)) ≠ 0 := sext8_ne (of_decide_eq_false hc)
      refine goS 5 rfl rfl rfl ?_; vrunV FatS_subst
      refine jS (ih _ _ _ ?_ ?_ (by omega) (noz_succ hz hb) ?_) rfl rfl
      · show k + 1 = (nl + 18446744073709551615#64).toNat
        rw [toNat_dec64 nl (by omega)]; omega
      · show o + 1 + ((nl + 18446744073709551615#64).toNat : Int) = ds.toNat
        rw [toNat_dec64 nl (by omega)]; omega
      · show Function.update g (d + o) ((BitVec.ofInt 8 (fs (s + o))).toNat : Int) = cpyAt d s fs fd (o + 1)
        rw [hg]; exact cpyAt_succ d s fs fd o ho

/-- Block 0 with dst = fd: dsize = 0 goes to block 8; otherwise blocks 1 and 2. -/
theorem s0V (hL0 : 0 ≤ L) (hLL : L < (Ls : Int)) (hLz : BitVec.ofInt 8 (fs (s + L)) = 0) (hLn : NoZ s fs L)
    (ds : BitVec 64) (hdsL : ds.toNat ≤ Ld) (H8 : H8V s d Ls Ld fs fd L R h ds)
    (da nl : BitVec 64) (os o1 o2 : Int) : TV s d Ls Ld fs R h 0 ds da nl os o1 o2 fd := by
  unfold TV; refine goS 0 rfl rfl rfl ?_
  by_cases h0 : ds.toNat = 0
  · vrunV FatS_subst
    refine jS (H8 _ _ _ ?_) rfl rfl
    unfold At8V
    exact Or.inl ⟨h0, Int.le_refl 0, Or.inr ⟨rfl, h0⟩, noz_zero s fs, (cpyAt_zero d s fs fd).symm⟩
  · vrunV FatS_subst
    refine goS 1 rfl rfl rfl ?_; vrunV FatS_subst
    exact jS (s2V s d Ls Ld fs fd L R h hL0 hLL hLz hLn ds hdsL H8 (ds.toNat - 1) ds 0 fd (by omega) (by omega)
      (Int.le_refl 0) (noz_zero s fs) (cpyAt_zero d s fs fd).symm) rfl rfl

end

/-- V1's result: strlcpy's value triple from its entry, given block 8's (`H8V`, V2's to prove). -/
theorem strlcpy_v1 (d s dsize : Int) (Ls Ld : Nat) (fs fd : Int → Int) (L : Int) (R : BitVec 64) (h : Int → Int)
    (hds : 0 ≤ dsize ∧ dsize ≤ Ld) (hL0 : 0 ≤ L) (hLL : L < (Ls : Int)) (hLz : BitVec.ofInt 8 (fs (s + L)) = 0)
    (hLn : NoZ s fs L) (H8 : H8V s d Ls Ld fs fd L R h (BitVec.ofInt 64 dsize)) :
    Triple (RegionAt s Ls fs ∗ RegionAt d Ld fd) (eStrlcpy d s dsize) (PostV s d Ls Ld fs R h) := by
  rw [eStrlcpy_eq]
  vrunV FatS_subst
  exact jS (s0V s d Ls Ld fs fd L R h hL0 hLL hLz hLn _ (ofInt_le hds) H8 _ _ _ _ _) rfl rfl

end Brownfield.SL

#print axioms Brownfield.SL.cpyAt_succ
#print axioms Brownfield.SL.s2V
#print axioms Brownfield.SL.strlcpy_v1
