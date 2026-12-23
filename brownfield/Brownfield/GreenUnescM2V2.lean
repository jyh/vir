/-
  STATUS-vir row 607 stage M2V2 (PREDICTIONS-M2-VALUE-1): THE VALUE of m2, sudo's fixed unescape loop with its two room checks
  deleted, over row 543's UNMODIFIED term. With L from's least zero and U = |unesc of from's bytes before L|: when U + 1 ≤ Lu (the
  EXACT boundary: the unescaped string and its NUL fit), m2 returns user_args itself (`pair true 0`), leaves from unchanged, and
  leaves user_args = the unescape, then a NUL, then fu beyond. No hypothesis on size, which m2 never reads; no NULL case.
  - The default (block 9), `*to++ = ' '` then `*--to = '\0'` at the same cell, then `ret`: CUT by t = 0 into two declarations
    (w9V0, w9Vs; PREDICTIONS-M2-VALUE-1's planned cut), w9V the wrapper.
  - (V-a), the caller's sizing at the least zero (L + 1 ≤ Lu), is the corollary `unesc_m2_value_hzc`.
  M2V1 is not edited.
-/
import Brownfield.GreenUnescM2V1
import Brownfield.GreenUnescV2

namespace Brownfield.SM
open VIRC VIRL1 VIRL2
open Brownfield.SL (NoZ)
open Brownfield.SU (isSp unesc unesc_keep unesc_sp unesc_esc bsN bsR allU put put_nil put_snoc PostV vT)

section
variable {fr ua : Int} {Lf Lu : Nat} {ff fu : Int → Int}

/-- The default at t = 0 (no probe at t − 1): the ' ' and then the NUL at cell 0, then `ret` user_args. -/
theorem w9V0 (sz sa : BitVec 64) (o : Int) (P : List Nat) (hP : (P.length : Int) = 0) (ht : (0 : Int) < Lu) :
    TVm fr ua Lf Lu ff vT (put ua (P ++ [0]) fu) 9 sz sa 0 o (put ua P fu) := by
  have hput : put ua (P ++ [0]) fu = Function.update (put ua P fu) (ua + 0) ((0 : Nat) : Int) := put_snoc ua P fu 0 hP
  unfold TVm; refine goRM rfl rfl ?_; unfold mRet
  vrunV FatM_subst
  refine ret_rule' rfl (fun σ h => ⟨rfl, ?_⟩)
  obtain ⟨σ1, σ2, hd, he, h1, h2⟩ := h
  refine ⟨σ1, σ2, hd, he, h1, ?_⟩
  rw [hput]
  convert h2 using 1
  funext a; simp only [Function.update_apply]; split_ifs <;> first | rfl | omega

/-- The default at t ≠ 0 (with the probe at t − 1): the ' ' and then the NUL at cell t, then `ret` user_args. -/
theorem w9Vs (sz sa : BitVec 64) (t o : Int) (P : List Nat) (hP : (P.length : Int) = t) (h0 : 0 ≤ t) (ht : t < Lu)
    (ht0 : ¬ t = 0) : TVm fr ua Lf Lu ff vT (put ua (P ++ [0]) fu) 9 sz sa t o (put ua P fu) := by
  have hput : put ua (P ++ [0]) fu = Function.update (put ua P fu) (ua + t) ((0 : Nat) : Int) := put_snoc ua P fu 0 hP
  unfold TVm; refine goRM rfl rfl ?_; unfold mRet
  vrunV FatM_subst
  refine ret_rule' rfl (fun σ h => ⟨rfl, ?_⟩)
  obtain ⟨σ1, σ2, hd, he, h1, h2⟩ := h
  refine ⟨σ1, σ2, hd, he, h1, ?_⟩
  rw [hput]
  convert h2 using 1
  funext a; simp only [Function.update_apply]; split_ifs <;> first | rfl | omega

/-- MV2: the default needs t < Lu (t = U: the ' ' and the NUL at the cell after the output); its two arms by t = 0. -/
theorem w9V (sz sa : BitVec 64) (t o : Int) (P : List Nat) (hP : (P.length : Int) = t) (h0 : 0 ≤ t) (ht : t < Lu) :
    TVm fr ua Lf Lu ff vT (put ua (P ++ [0]) fu) 9 sz sa t o (put ua P fu) := by
  by_cases ht0 : t = 0
  · subst ht0; exact w9V0 sz sa o P hP ht
  · exact w9Vs sz sa t o P hP h0 ht ht0

/-- Block 0: size.addr := size, to := user_args (offset 0), from.addr := from (offset 0), then M2V1's loop at (0, 0, []). -/
theorem w0V {L : Int} {v0 : Atom₂} {hU : Int → Int} (sz sa : BitVec 64) (hUL : ((allU fr ff L).length : Int) ≤ Lu)
    (hL0 : 0 ≤ L) (hLL : L < (Lf : Int)) (hLz : BitVec.ofInt 8 (ff (fr + L)) = 0) (hLn : NoZ fr ff L)
    (H9 : H9mV fr ua Lf Lu ff fu L v0 hU sz sz) (t o : Int) : TVm fr ua Lf Lu ff v0 hU 0 sz sa t o fu := by
  unfold TVm; refine goM 0 rfl rfl rfl ?_; vrunV FatM_subst
  have H := w1V sz sz hUL hL0 hLL hLz hLn H9 _ 0 0 [] rfl (Int.le_refl 0) hL0 rfl rfl
  rw [put_nil] at H
  exact jM H rfl rfl

end

/-- MV1: THE VALUE of m2 over row 543's unmodified `--movechk` term, on L's four facts and the EXACT boundary U + 1 ≤ Lu. -/
theorem unesc_m2_value (ua fr size : Int) (Lu Lf : Nat) (fu ff : Int → Int) (L : Int) (hL0 : 0 ≤ L)
    (hLL : L < (Lf : Int)) (hLz : BitVec.ofInt 8 (ff (fr + L)) = 0) (hLn : NoZ fr ff L)
    (hU : ((allU fr ff L).length : Int) + 1 ≤ Lu) :
    Triple (RegionAt fr Lf ff ∗ RegionAt ua Lu fu) (eUnescM2 ua size fr)
      (PostV fr ua Lf Lu ff vT (put ua (allU fr ff L ++ [0]) fu)) := by
  rw [eUnescM2_eq]
  vrunV FatM_subst
  refine jM (w0V _ _ (by omega) hL0 hLL hLz hLn ?_ _ _) rfl rfl
  intro t hUt
  exact w9V _ _ t L (allU fr ff L) hUt (by omega) (by omega)

/-- unesc never lengthens: a dropped backslash shortens, every other byte is kept. -/
theorem unesc_len : ∀ l : List Nat, (unesc l).length ≤ l.length
  | [] => by simp [unesc]
  | [_] => by simp [unesc]
  | b :: c :: r => by
    by_cases hb : b = 92
    · subst hb
      cases hs : isSp c
      · rw [unesc_esc hs]; have := unesc_len r; simp only [List.length_cons]; omega
      · rw [unesc_sp hs]; have := unesc_len (c :: r); simp only [List.length_cons] at this ⊢; omega
    · rw [unesc_keep hb]; have := unesc_len (c :: r); simp only [List.length_cons] at this ⊢; omega

/-- k of from's bytes are k bytes. -/
theorem bsN_len (fr : Int) (ff : Int → Int) : ∀ (k : Nat) (o : Int), (bsN fr ff k o).length = k
  | 0, _ => rfl
  | k + 1, o => by rw [bsN, List.length_cons, bsN_len fr ff k (o + 1)]

/-- MV9, (V-a): the caller's sizing at the least zero, L + 1 ≤ Lu, gives the boundary, since U ≤ L. -/
theorem unesc_m2_value_hzc (ua fr size : Int) (Lu Lf : Nat) (fu ff : Int → Int) (L : Int) (hL0 : 0 ≤ L)
    (hLL : L < (Lf : Int)) (hLz : BitVec.ofInt 8 (ff (fr + L)) = 0) (hLn : NoZ fr ff L) (hLU : L + 1 ≤ (Lu : Int)) :
    Triple (RegionAt fr Lf ff ∗ RegionAt ua Lu fu) (eUnescM2 ua size fr)
      (PostV fr ua Lf Lu ff vT (put ua (allU fr ff L ++ [0]) fu)) := by
  refine unesc_m2_value ua fr size Lu Lf fu ff L hL0 hLL hLz hLn ?_
  have h1 : (allU fr ff L).length ≤ (bsR fr ff L 0).length := unesc_len (bsR fr ff L 0)
  have h2 : (bsR fr ff L 0).length = (L - 0).toNat := bsN_len fr ff _ 0
  omega

end Brownfield.SM

#print axioms Brownfield.SM.w9V
#print axioms Brownfield.SM.unesc_m2_value
#print axioms Brownfield.SM.unesc_m2_value_hzc
