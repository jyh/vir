/-
  STATUS-vir row 548, D6 value stage DV2 (PREDICTIONS-SUDO-D6-VALUE-2): the OUTER loop and THE CLAIM, over the UNMODIFIED term
  TL_unesc_packed_fixed_mc. With zs the argument ends (Seg: successive least zeros), S = joinS (each argument's unescape, then
  one space) and D = size as size_t:
  - |S| ≤ D: user_args = S with its last byte (the last space) overwritten by NUL, then fu; the result is user_args itself;
  - D < |S|: user_args = the first D bytes of S, then fu; the result is NULL.
  from is unchanged in both. The outer loop d1V runs at block 1 by induction on k.addr's value; its succ case enters DV1's d3V
  with R := 32 :: joinS (z + 1) zs', and discharges d3V's premises: H11d by the NULL lemma (shared with block 13's NULL), H13 by
  block 13's lemma into the next outer trip. GreenUnesc1, GreenUnescV1, GreenUnescV2, GreenUnescD6 and GreenUnescD6V1 are not
  edited.
-/
import Brownfield.GreenUnescV2
import Brownfield.GreenUnescD6V1

namespace Brownfield.SD
open VIRC VIRL1 VIRL2
open Brownfield.SU (PostV unesc bsR put put_snoc put_nil room_ge room_lt vT vF)

/-! ## The definitions (pinned in PREDICTIONS-SUDO-D6-VALUE-2) -/

/-- zs lists the argument ends from o: each z is from's least zero at or after the previous end (k arguments, back to back). -/
def Seg (fr : Int) (Lf : Nat) (ff : Int → Int) : Int → List Int → Prop
  | _, [] => True
  | o, z :: zs => o ≤ z ∧ z < (Lf : Int) ∧ BitVec.ofInt 8 (ff (fr + z)) = 0 ∧ NoZr fr ff o z ∧ Seg fr Lf ff (z + 1) zs

/-- S: each argument's unescape, followed by one space. -/
def joinS (fr : Int) (ff : Int → Int) : Int → List Int → List Nat
  | _, [] => []
  | o, z :: zs => unesc (bsR fr ff z o) ++ (32 :: joinS fr ff (z + 1) zs)

/-- The claim's result and user_args, by the case |S| ≤ D. -/
def vOfP (S : List Nat) (D : Nat) : Atom₂ := if S.length < D then vT else vF
def hOfP (ua : Int) (fu : Int → Int) (S : List Nat) (D : Nat) : Int → Int :=
  if S.length ≤ D then put ua (S.dropLast ++ [0]) fu else put ua (S.take D) fu

/-! ## The two helpers (DX3) -/

/-- put_last: overwriting the last of S with 0 gives `put (S.dropLast ++ [0])`. -/
theorem put_last (ua : Int) (S : List Nat) (fu : Int → Int) {t : Int} (hS : (S.length : Int) = t) (h1 : 1 ≤ t) :
    put ua (S.dropLast ++ [0]) fu = Function.update (put ua S fu) (ua + (t - 1)) ((0 : Nat) : Int) := by
  have hne : S ≠ [] := by rintro rfl; simp at hS; omega
  have hd : ((S.dropLast).length : Int) = t - 1 := by rw [List.length_dropLast]; omega
  conv_rhs => rw [← List.dropLast_concat_getLast hne]
  rw [put_snoc ua _ fu _ hd, put_snoc ua _ fu _ hd, Function.update_idem]

section
variable {fr ua : Int} {Lf Lu : Nat} {ff fu : Int → Int} {S : List Nat}

/-- Block 18 with the flag set: NULL, user_args as it stands. -/
theorem d18F (g : Int → Int) (sz kk sa ka : BitVec 64) (t o r : Int) :
    TVd fr ua Lf Lu ff vF g 18 sz kk sa ka t o r true g := by
  unfold TVd; refine goRD rfl rfl ?_; unfold dRet
  vrunV FatD_subst
  exact ret_rule' rfl (fun _ h => ⟨rfl, h⟩)

/-- Block 18 with the flag clear and r = 0: user_args itself. -/
theorem d18T (g : Int → Int) (sz kk sa ka : BitVec 64) (t o : Int) :
    TVd fr ua Lf Lu ff vT g 18 sz kk sa ka t o 0 false g := by
  unfold TVd; refine goRD rfl rfl ?_; unfold dRet
  vrunV FatD_subst
  exact ret_rule' rfl (fun _ h => ⟨rfl, h⟩)

/-- Blocks 11 and 14: `return NULL;` sets the flag, then block 18. -/
theorem d11V (g : Int → Int) (sz kk sa ka : BitVec 64) (t o r : Int) (fl : Bool) :
    TVd fr ua Lf Lu ff vF g 11 sz kk sa ka t o r fl g := by
  unfold TVd; refine goD 11 rfl rfl rfl ?_; vrunV FatD_subst
  exact jD (d18F g _ _ _ _ _ _ _) rfl rfl

theorem d14V (g : Int → Int) (sz kk sa ka : BitVec 64) (t o r : Int) (fl : Bool) :
    TVd fr ua Lf Lu ff vF g 14 sz kk sa ka t o r fl g := by
  unfold TVd; refine goD 14 rfl rfl rfl ?_; vrunV FatD_subst
  exact jD (d18F g _ _ _ _ _ _ _) rfl rfl

/-- THE NULL lemma (DX2, DX3), shared by block 11 (H11d) and block 13: with P ++ q = S, q ≠ [] and |P| = t = D, the claim's
  case is D < |S|, so the result is NULL and user_args = put (S.take D) = put P. -/
theorem nullV (n : Nat) (sz kk sa ka : BitVec 64) (t o r : Int) (fl : Bool)
    (hn : ∀ g, TVd fr ua Lf Lu ff vF g n sz kk sa ka t o r fl g) (P q : List Nat) (hq : q ≠ []) (hall : P ++ q = S)
    (hP : (P.length : Int) = t) (ht : t = sa.toNat) :
    TVd fr ua Lf Lu ff (vOfP S sa.toNat) (hOfP ua fu S sa.toNat) n sz kk sa ka t o r fl (put ua P fu) := by
  have hl := congrArg List.length hall
  rw [List.length_append] at hl
  have hq1 : 0 < q.length := List.length_pos_iff.mpr hq
  have hlt : ¬ S.length ≤ sa.toNat := by omega
  have htk : S.take sa.toNat = P := by rw [← hall, show sa.toNat = P.length by omega, List.take_left]
  simp only [vOfP, hOfP, if_neg hlt, htk]
  exact hn _

/-- Block 13 (while.end): the room check; NULL at t = D (block 14, the NULL lemma with q = 32 :: rest), or `*to++ = ' '` (15)
  and for.inc (16): k.addr − 1, from past the NUL, back to block 1 with P extended by the space (H1). -/
theorem d13V (sz kk sa ka : BitVec 64) (hsz : sa.toNat ≤ Lu) (t o r : Int) (fl : Bool) (P rest : List Nat)
    (hP : (P.length : Int) = t) (h0 : 0 ≤ t) (ht : t ≤ sa.toNat) (ho : 0 ≤ o) (hoL : o < Lf) (hall : P ++ (32 :: rest) = S)
    (H1 : t < sa.toNat → TVd fr ua Lf Lu ff (vOfP S sa.toNat) (hOfP ua fu S sa.toNat) 1 sz kk sa
      (ka + BitVec.ofNat 64 18446744073709551615) (t + 1) (o + 1) r fl (put ua (P ++ [32]) fu)) :
    TVd fr ua Lf Lu ff (vOfP S sa.toNat) (hOfP ua fu S sa.toNat) 13 sz kk sa ka t o r fl (put ua P fu) := by
  unfold TVd; refine goD 13 rfl rfl rfl ?_; vrunV FatD_subst
  refine ite_cases rfl rfl (fun hc => ?_) (fun hc => ?_)
  · exact jD (nullV 14 sz kk sa ka t o r fl (fun g => d14V g sz kk sa ka t o r fl) P _ (List.cons_ne_nil _ _) hall hP
      (room_ge h0 ht hc)) rfl rfl
  · have htl : t < sa.toNat := room_lt h0 ht hc
    refine goD 15 rfl rfl rfl ?_; vrunV FatD_subst
    refine goD 16 rfl rfl rfl ?_; vrunV FatD_subst
    have H := H1 htl
    rw [put_snoc ua P fu 32 hP] at H
    exact jD H rfl rfl

/-- Block 17 (for.end): `*--to = '\0'` at t − 1 overwrites S's last byte (put_last), retval := user_args (r := 0, the flag
  clear), then block 18: user_args itself. -/
theorem d17V (sz kk sa ka : BitVec 64) (hsz : sa.toNat ≤ Lu) (t o r : Int) (fl : Bool) (S' : List Nat)
    (hS : (S'.length : Int) = t) (h1 : 1 ≤ t) (ht : t ≤ sa.toNat) :
    TVd fr ua Lf Lu ff vT (put ua (S'.dropLast ++ [0]) fu) 17 sz kk sa ka t o r fl (put ua S' fu) := by
  unfold TVd; refine goD 17 rfl rfl rfl ?_
  have hput := put_last ua S' fu hS h1
  by_cases ht1 : t = 1
  · subst ht1; vrunV FatD_subst
    refine jD (pre_conseq (fun σ h => ?_) (d18T (put ua (S'.dropLast ++ [0]) fu) sz kk sa ka _ o)) rfl rfl
    obtain ⟨σ1, σ2, hd, he, h1', h2⟩ := h
    refine ⟨σ1, σ2, hd, he, h1', ?_⟩
    rw [hput]
    convert h2 using 1 <;> (funext a; simp only [Function.update_apply]; try (split_ifs <;> first | rfl | omega))
  · vrunV FatD_subst
    refine jD (pre_conseq (fun σ h => ?_) (d18T (put ua (S'.dropLast ++ [0]) fu) sz kk sa ka _ o)) rfl rfl
    obtain ⟨σ1, σ2, hd, he, h1', h2⟩ := h
    refine ⟨σ1, σ2, hd, he, h1', ?_⟩
    rw [hput]
    convert h2 using 1 <;> (funext a; simp only [Function.update_apply]; try (split_ifs <;> first | rfl | omega))

/-- DX2: the OUTER loop at block 1, by induction on j, k.addr's value. The invariant: P ++ joinS o zs = S, |zs| = j, Seg o zs,
  |P| = t, 0 ≤ t ≤ D, and t ≥ 1 once j = 0 (with safety's 0 ≤ o). Block 1's test is decided by the stepper. -/
theorem d1V (sz kk sa : BitVec 64) (hsz : sa.toNat ≤ Lu) (r : Int) (fl : Bool) :
    ∀ (j : Nat) (ka : BitVec 64) (t o : Int) (P : List Nat) (zs : List Int), ka.toNat = j → zs.length = j →
      Seg fr Lf ff o zs → 0 ≤ o → (P.length : Int) = t → 0 ≤ t → t ≤ sa.toNat → (j = 0 → 1 ≤ t) →
      P ++ joinS fr ff o zs = S →
      TVd fr ua Lf Lu ff (vOfP S sa.toNat) (hOfP ua fu S sa.toNat) 1 sz kk sa ka t o r fl (put ua P fu) := by
  intro j
  induction j with
  | zero =>
    intro ka t o P zs hj hz _ _ hP _ htD h1 hall
    have hzs : zs = [] := List.eq_nil_of_length_eq_zero hz
    subst hzs
    have hPS : P = S := by simpa [joinS] using hall
    rw [← hPS]
    have hle : P.length ≤ sa.toNat := by omega
    simp only [vOfP, hOfP, if_pos hle]
    unfold TVd; refine goD 1 rfl rfl rfl ?_; vrunV FatD_subst
    exact jD (d17V sz kk sa ka hsz t o r fl P hP (h1 rfl) htD) rfl rfl
  | succ n ih =>
    intro ka t o P zs hj hz hseg ho hP ht0 htD _ hall
    cases zs with
    | nil => simp at hz
    | cons z zs' =>
      obtain ⟨hoz, hzL, hz0, hnz, hrest⟩ := hseg
      have hz' : zs'.length = n := by simpa using hz
      simp only [joinS] at hall
      have H11 : H11d fr ua Lf Lu ff fu S (vOfP S sa.toNat) (hOfP ua fu S sa.toNat) sz kk sa ka r fl :=
        fun t' o' P' q hP' ht' hq happ =>
          nullV 11 sz kk sa ka t' o' r fl (fun g => d11V g sz kk sa ka t' o' r fl) P' q hq happ hP' ht'
      have H13 : ∀ (t' : Int) (P' : List Nat), (P'.length : Int) = t' → t' ≤ sa.toNat →
          P' ++ (32 :: joinS fr ff (z + 1) zs') = S →
          TVd fr ua Lf Lu ff (vOfP S sa.toNat) (hOfP ua fu S sa.toNat) 13 sz kk sa ka t' z r fl (put ua P' fu) :=
        fun t' P' hP' ht' happ => d13V sz kk sa ka hsz t' z r fl P' _ hP' (by omega) ht' (by omega) hzL happ
          (fun htl => ih _ (t' + 1) (z + 1) (P' ++ [32]) zs' (by rw [toNat_dec64 ka (by omega)]; omega) hz' hrest
            (by omega) (by simp; omega) (by omega) (by omega) (fun _ => by omega)
            (by rw [List.append_assoc, List.singleton_append]; exact happ))
      unfold TVd; refine goD 1 rfl rfl rfl ?_; vrunV FatD_subst
      refine goD 2 rfl rfl rfl ?_; vrunV FatD_subst
      exact jD (d3V sz kk sa ka hsz o z ho hzL hz0 hnz _ r fl H11 H13 _ t o P rfl (Int.le_refl o) hoz ht0 hP htD hall)
        rfl rfl

/-- Block 0: size.addr := size, k.addr := k, to := user_args, from.addr := from, r := 0, the flag clear, then the outer loop
  at (j = |zs|, t = 0, o = 0, P = []). -/
theorem d0V (size k : Int) (hsz : (BitVec.ofInt 64 size).toNat ≤ Lu) (zs : List Int)
    (hk : (BitVec.ofInt 64 k).toNat = zs.length) (hne : zs ≠ []) (hseg : Seg fr Lf ff 0 zs)
    (sa ka : BitVec 64) (t o r : Int) (fl : Bool) :
    TVd fr ua Lf Lu ff (vOfP (joinS fr ff 0 zs) (BitVec.ofInt 64 size).toNat)
      (hOfP ua fu (joinS fr ff 0 zs) (BitVec.ofInt 64 size).toNat) 0 (BitVec.ofInt 64 size) (BitVec.ofInt 64 k) sa ka t o r fl
      fu := by
  unfold TVd; refine goD 0 rfl rfl rfl ?_; vrunV FatD_subst
  have H := d1V (ua := ua) (fu := fu) (BitVec.ofInt 64 size) (BitVec.ofInt 64 k) (BitVec.ofInt 64 size) hsz 0 false _
    (BitVec.ofInt 64 k) 0 0 [] zs rfl hk.symm hseg (Int.le_refl 0) (by simp) (Int.le_refl 0) (by omega)
    (fun h => absurd (List.eq_nil_of_length_eq_zero (by omega)) hne) (List.nil_append _)
  rw [put_nil] at H
  exact jD H rfl rfl

end

/-- DX1: THE VALUE of D6, sudo's FIXED unescape loop over k ≠ 0 arguments packed in one from region, over T's unmodified
  `--movechk` term. Hypotheses: size's size_t reading fits user_args, k's reading is the number of arguments, k ≠ 0, and Seg.
  No sizing equation. -/
theorem unesc_packed_value (ua fr size k : Int) (Lu Lf : Nat) (fu ff : Int → Int) (zs : List Int)
    (hsz : (BitVec.ofInt 64 size).toNat ≤ Lu) (hk : (BitVec.ofInt 64 k).toNat = zs.length) (hne : zs ≠ [])
    (hseg : Seg fr Lf ff 0 zs) :
    Triple (RegionAt fr Lf ff ∗ RegionAt ua Lu fu) (eUnescPacked ua size fr k)
      (PostV fr ua Lf Lu ff (vOfP (joinS fr ff 0 zs) (BitVec.ofInt 64 size).toNat)
        (hOfP ua fu (joinS fr ff 0 zs) (BitVec.ofInt 64 size).toNat)) := by
  rw [eUnescPacked_eq]
  vrunV FatD_subst
  exact jD (d0V size k hsz zs hk hne hseg _ _ _ _ _ _) rfl rfl

end Brownfield.SD

#print axioms Brownfield.SD.d1V
#print axioms Brownfield.SD.unesc_packed_value
