/-
  STATUS-vir row 537 stage 1 (PREDICTIONS-STRLCPY-TRIPLE-1): OpenBSD strlcpy's chain and copy loop at L2, on the block stepper,
  over T's UNMODIFIED --movechk term (TL_strlcpy_mc.lean, generated). Two regions: src LEFT (`RegionAt s Ls fs`, only loaded) and
  dst RIGHT (`RegionAt d Ld g`, stored; g is universally quantified at every entry). Block 8's triple is a PREMISE (`H8T`), which
  stage 2 proves. The copy loop carries "no zero byte in src[0, o)" (`NoZ`) in the term's own reading of a byte (`ofInt 8`); with
  hnul it gives the src load's bound. dsize is read as `ds.toNat` throughout, so no `dsize < 2^64` hypothesis is needed.
-/
import Brownfield.StepperV
import Brownfield.TL_strlcpy_mc

namespace Brownfield.SLmut
open VIRC VIRL1 VIRL2

def DlS : Tm₂ := raiseT tl_strlcpy_mc_body
def FatS : Atom₂ := .fix tunit tunit DlS

/-- SA1: T's dispatcher for strlcpy is a `chain` of 15 tested blocks and a default (kernel-checked, every tag). -/
theorem sl_chain : tl_strlcpy_mc_body = chain 0 (splitN 64 tl_strlcpy_mc_body).1 (splitN 64 tl_strlcpy_mc_body).2 := rfl
example : (splitN 64 tl_strlcpy_mc_body).1.length = 15 := rfl

/-- Block 15, `if.end18`, is the chain's default: `src − osrc − 1` under `sub nsw`, returned. -/
def slRet : Code := .letOp (.m (.ofInt .w64)) [(.prim .sub [(.fst (.snd (.snd (.snd (.snd (.snd (.var 0))))))),
    (.fst (.snd (.snd (.snd (.snd (.var 0))))))])]
  (.letOp (.m (.chk .subNsw .w64)) [(.var 0), (.const (.bits .w64 (BitVec.ofNat Width.w64.n 1)))] (.ret (.var 0)))
theorem sl_default : (splitN 64 tl_strlcpy_mc_body).2 = slRet := rfl

theorem FatS_subst (k : Nat) (v : Atom₂) : Atom.subst FatS k v = FatS :=
  Atom.subst_wfB FatS v (n := 0) rfl (Nat.zero_le k)

def bv (x : BitVec 64) : Atom₂ := .const (.bits .w64 x)

/-- T's state: the tag, then [dsize, dsize.addr, nleft] as `bits 64`, the offsets of osrc, src.addr and dst.addr, dst's and
  src's capabilities. -/
def sS (k : Nat) (ds da nl : BitVec 64) (os o1 o2 d s : Int) : Atom₂ :=
  .pair (.const (.int k)) (.pair (bv ds) (.pair (bv da) (.pair (bv nl) (.pair (.const (.int os)) (.pair (.const (.int o1))
    (.pair (.const (.int o2)) (.pair (.const (.cap d)) (.pair (.const (.cap s)) (.const (.int 0))))))))))

/-- The claim's post: src unchanged, dst holds something. -/
def PostS (s d : Int) (Ls Ld : Nat) (fs : Int → Int) : Atom₂ → Assn :=
  fun _ => RegionAt s Ls fs ∗ (fun σ => ∃ g, RegionAt d Ld g σ)

/-- The triple from block k's entry, with dst's contents g. -/
def TS (s d : Int) (Ls Ld : Nat) (fs : Int → Int) (k : Nat) (ds da nl : BitVec 64) (os o1 o2 : Int) (g : Int → Int) : Prop :=
  Triple (RegionAt s Ls fs ∗ RegionAt d Ld g) (.app FatS (sS k ds da nl os o1 o2 d s)) (PostS s d Ls Ld fs)

/-- No zero byte in src[0, o), in the term's own reading of a byte. -/
def NoZ (s : Int) (fs : Int → Int) (o : Int) : Prop := ∀ j, 0 ≤ j → j < o → BitVec.ofInt 8 (fs (s + j)) ≠ 0

/-- What stage 1 hands block 8: the loop ended by its count (nleft = 0, o = dsize − 1, or o = 0 when dsize = 0, and no zero in
  src[0, o)), or by a copied zero (nleft ≠ 0, 1 ≤ o ≤ Ls). -/
def At8 (s : Int) (Ls : Nat) (fs : Int → Int) (ds nl : BitVec 64) (o : Int) : Prop :=
  (nl.toNat = 0 ∧ 0 ≤ o ∧ (o + 1 = ds.toNat ∨ (o = 0 ∧ ds.toNat = 0)) ∧ NoZ s fs o) ∨ (nl.toNat ≠ 0 ∧ 1 ≤ o ∧ o ≤ Ls)

/-- Block 8's triple from every state stage 1 can hand it: stage 1's one premise. -/
def H8T (s d : Int) (Ls Ld : Nat) (fs : Int → Int) (ds : BitVec 64) : Prop :=
  ∀ (nl : BitVec 64) (o : Int) (g : Int → Int), At8 s Ls fs ds nl o → TS s d Ls Ld fs 8 ds ds nl 0 o o g

theorem noz_zero (s : Int) (fs : Int → Int) : NoZ s fs 0 := fun _ hj hj' => absurd hj' (by omega)

theorem noz_succ {s o : Int} {fs : Int → Int} (h : NoZ s fs o) (hb : BitVec.ofInt 8 (fs (s + o)) ≠ 0) : NoZ s fs (o + 1) := by
  intro j hj hj'
  by_cases hjo : j < o
  · exact h j hj hjo
  · have hj2 : j = o := by omega
    subst hj2; exact hb

/-- hnul and no zero in src[0, o) bound o inside src. -/
theorem noz_lt {s : Int} {Ls : Nat} {fs : Int → Int} (hnul : ∃ k : Int, 0 ≤ k ∧ k < (Ls : Int) ∧ BitVec.ofInt 8 (fs (s + k)) = 0)
    {o : Int} (h : NoZ s fs o) : o < Ls := by
  obtain ⟨k, hk0, hkL, hk⟩ := hnul
  by_cases hc : o < (Ls : Int)
  · exact hc
  · exact absurd hk (h k hk0 (by omega))

/-- The copy loop's test: `sext i8 → i32` then `icmp eq 0` reads a nonzero byte as nonzero. -/
theorem sext8_ne {x : BitVec 8} (h : ¬ (BitVec.signExtend 32 x = 0#32)) : x ≠ 0 := by
  rintro rfl; exact h (by decide)

theorem goS {P : Assn} {Q : Atom₂ → Assn} {a v : Atom₂} {c : Code} (t : Nat) (ha : Atom.eval a = some v)
    (hv : Atom.eval (.fst (Atom.subst v 0 FatS)) = some (.const (.int t)))
    (hb : (splitN 64 tl_strlcpy_mc_body).1[t]? = some c)
    (h : Triple P (((raiseT c).subst 0 v).subst 0 FatS) Q) : Triple P (.app FatS a) Q :=
  enter t sl_chain ha hv hb h

theorem jS {P : Assn} {Q : Atom₂ → Assn} {a a' v : Atom₂} (h : Triple P (.app FatS a') Q)
    (ha : Atom.eval a = some v) (ha' : Atom.eval a' = some v) : Triple P (.app FatS a) Q :=
  jump_congr h ha ha'

section
variable (s d : Int) (Ls Ld : Nat) (fs : Int → Int)

/-- SA2: the copy loop at while.cond (block 2), by induction on nleft: o_src = o_dst = o, o + nleft = dsize, nleft ≥ 1, and no
  zero in src[0, o). One trip (blocks 2, 3, 5) per step; the break (3 → 4 → 7) and the count's end (2 → 6 → 7) reach block 8. -/
theorem s2 (ds : BitVec 64) (hdsL : ds.toNat ≤ Ld)
    (hnul : ∃ k : Int, 0 ≤ k ∧ k < (Ls : Int) ∧ BitVec.ofInt 8 (fs (s + k)) = 0) (H8 : H8T s d Ls Ld fs ds) :
    ∀ (k : Nat) (nl : BitVec 64) (o : Int) (g : Int → Int), k + 1 = nl.toNat → o + nl.toNat = ds.toNat → 0 ≤ o →
      True → TS s d Ls Ld fs 2 ds ds nl 0 o o g := by
  intro k
  induction k with
  | zero =>
    intro nl o g hk hinv ho hz
    unfold TS; refine goS 2 rfl rfl rfl ?_; vrunV FatS_subst
    refine goS 6 rfl rfl rfl ?_; vrunV FatS_subst
    refine goS 7 rfl rfl rfl ?_; vrunV FatS_subst
    refine jS (H8 _ _ _ ?_) rfl rfl
    unfold At8
    refine Or.inl ⟨?_, ho, Or.inl ?_, hz⟩
    · show (nl + 18446744073709551615#64).toNat = 0
      rw [toNat_dec64 nl (by omega)]; omega
    · omega
  | succ k ih =>
    intro nl o g hk hinv ho hz
    have hoLs : o < Ls := noz_lt hnul hz
    unfold TS; refine goS 2 rfl rfl rfl ?_; vrunV FatS_subst
    refine goS 3 rfl rfl rfl ?_; vrunV FatS_subst
    refine ite_cases rfl rfl (fun _ => ?_) (fun hc => ?_)
    · refine goS 4 rfl rfl rfl ?_; vrunV FatS_subst
      refine goS 7 rfl rfl rfl ?_; vrunV FatS_subst
      refine jS (H8 _ _ _ ?_) rfl rfl
      unfold At8
      refine Or.inr ⟨?_, by omega, by omega⟩
      show (nl + 18446744073709551615#64).toNat ≠ 0
      rw [toNat_dec64 nl (by omega)]; omega
    · have hb : BitVec.ofInt 8 (fs (s + o)) ≠ 0 := sext8_ne (of_decide_eq_false hc)
      refine goS 5 rfl rfl rfl ?_; vrunV FatS_subst
      refine jS (ih _ _ _ ?_ ?_ (by omega) (noz_succ hz hb)) rfl rfl
      · show k + 1 = (nl + 18446744073709551615#64).toNat
        rw [toNat_dec64 nl (by omega)]; omega
      · show o + 1 + ((nl + 18446744073709551615#64).toNat : Int) = ds.toNat
        rw [toNat_dec64 nl (by omega)]; omega

/-- Block 0: dsize = 0 goes to block 8; otherwise blocks 1 and 2, with nleft = dsize and every offset 0. -/
theorem s0 (ds : BitVec 64) (hdsL : ds.toNat ≤ Ld)
    (hnul : ∃ k : Int, 0 ≤ k ∧ k < (Ls : Int) ∧ BitVec.ofInt 8 (fs (s + k)) = 0) (H8 : H8T s d Ls Ld fs ds)
    (da nl : BitVec 64) (os o1 o2 : Int) (g : Int → Int) : TS s d Ls Ld fs 0 ds da nl os o1 o2 g := by
  unfold TS; refine goS 0 rfl rfl rfl ?_
  by_cases h0 : ds.toNat = 0
  · vrunV FatS_subst
    refine jS (H8 _ _ _ ?_) rfl rfl
    unfold At8
    exact Or.inl ⟨h0, Int.le_refl 0, Or.inr ⟨rfl, h0⟩, noz_zero s fs⟩
  · vrunV FatS_subst
    refine goS 1 rfl rfl rfl ?_; vrunV FatS_subst
    exact jS (s2 s d Ls Ld fs ds hdsL hnul H8 (ds.toNat - 1) ds 0 g (by omega) (by omega) (Int.le_refl 0) (noz_zero s fs)) rfl rfl

end

/-- The lifted program: T's term for `strlcpy(dst, src, dsize)`, with dst's capability at d and src's at s. -/
def eStrlcpy (d s dsize : Int) : Tm₂ := raiseT (tl_strlcpy_mc d s dsize)

/-- The entry with the dispatcher's fix atom FOLDED as `FatS`. -/
theorem eStrlcpy_eq (d s dsize : Int) : eStrlcpy d s dsize =
    .letOp (.m (.ofInt .w64)) [.const (.int dsize)] tunit
      (.app FatS (.pair (.const (.int 0)) (.pair (.var 0) (.pair (bv 0) (.pair (bv 0) (.pair (.const (.int 0))
        (.pair (.const (.int 0)) (.pair (.const (.int 0)) (.pair (.const (.cap d)) (.pair (.const (.cap s))
          (.const (.int 0)))))))))))) := rfl

/-- Stage 1's result: strlcpy's triple from its entry, given block 8's (`H8T`, stage 2's to prove). -/
theorem strlcpy_of_b8 (d s dsize : Int) (Ls Ld : Nat) (fs g : Int → Int) (hds : 0 ≤ dsize ∧ dsize ≤ Ld)
    (hnul : ∃ k : Int, 0 ≤ k ∧ k < (Ls : Int) ∧ BitVec.ofInt 8 (fs (s + k)) = 0)
    (H8 : H8T s d Ls Ld fs (BitVec.ofInt 64 dsize)) :
    Triple (RegionAt s Ls fs ∗ RegionAt d Ld g) (eStrlcpy d s dsize) (PostS s d Ls Ld fs) := by
  have hdsL : (BitVec.ofInt 64 dsize).toNat ≤ Ld := by
    have hlt := (BitVec.ofInt 64 dsize).isLt
    by_cases hbig : dsize < 2 ^ 64
    · rw [BitVec.toNat_ofInt, Int.emod_eq_of_lt hds.1 (by exact_mod_cast hbig)]; omega
    · omega
  rw [eStrlcpy_eq]
  vrunV FatS_subst
  exact jS (s0 s d Ls Ld fs _ hdsL hnul H8 _ _ _ _ _ g) rfl rfl

end Brownfield.SLmut

#print axioms Brownfield.SLmut.s2
#print axioms Brownfield.SLmut.strlcpy_of_b8
