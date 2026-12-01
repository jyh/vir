/-
  STATUS-vir row 546 stage V2 (PREDICTIONS-SUDO-VALUE-2): the VALUE of sudo's FIXED unescape loop (narrowed), over stage 1's
  UNMODIFIED term. With L from's least zero, U = |unesc of from's bytes before L| and D = size as size_t:
  - U < D: user_args = the unescape, then a NUL, then fu beyond; the result is user_args itself (`pair true 0`);
  - D ≤ U: user_args = the first D bytes of the unescape, then fu; the result is NULL (`pair false 0`).
  from is unchanged in both. Hypotheses: hsz and L's four facts; no sizing equation. V1 (the loop, u1V) is not edited: its two
  premises are discharged here per case, one of them vacuously in each.
-/
import Brownfield.GreenUnescV1

namespace Brownfield.SU
open VIRC VIRL1 VIRL2
open Brownfield.SL (NoZ)

/-- user_args itself, and NULL. -/
def vT : Atom₂ := .pair (.const (.bool true)) (.const (.int 0))
def vF : Atom₂ := .pair (.const (.bool false)) (.const (.int 0))

/-- The claim's result and user_args, by the case U < D. -/
def vOf (A : List Nat) (D : Nat) : Atom₂ := if A.length < D then vT else vF
def hOf (ua : Int) (fu : Int → Int) (A : List Nat) (D : Nat) : Int → Int :=
  if A.length < D then put ua (A ++ [0]) fu else put ua (A.take D) fu

section
variable {fr ua : Int} {Lf Lu : Nat} {ff fu : Int → Int} {L : Int}

/-- Block 14 with the flag set: NULL, user_args as it stands. -/
theorem u14F (g : Int → Int) (sz sa : BitVec 64) (t o r : Int) : TV fr ua Lf Lu ff vF g 14 sz sa t o r true g := by
  unfold TV; refine goRU rfl rfl ?_; unfold uRet
  vrunV FatU_subst
  exact ret_rule' rfl (fun _ h => ⟨rfl, h⟩)

/-- Block 14 with the flag clear and r = 0: user_args itself. -/
theorem u14T (g : Int → Int) (sz sa : BitVec 64) (t o : Int) : TV fr ua Lf Lu ff vT g 14 sz sa t o 0 false g := by
  unfold TV; refine goRU rfl rfl ?_; unfold uRet
  vrunV FatU_subst
  exact ret_rule' rfl (fun _ h => ⟨rfl, h⟩)

/-- Blocks 9 and 12: `return NULL;` sets the flag, then block 14. -/
theorem u9F (g : Int → Int) (sz sa : BitVec 64) (t o r : Int) (fl : Bool) : TV fr ua Lf Lu ff vF g 9 sz sa t o r fl g := by
  unfold TV; refine goU 9 rfl rfl rfl ?_; vrunV FatU_subst
  exact jU (u14F g sz sa _ _ _) rfl rfl

theorem u12F (g : Int → Int) (sz sa : BitVec 64) (t o r : Int) (fl : Bool) : TV fr ua Lf Lu ff vF g 12 sz sa t o r fl g := by
  unfold TV; refine goU 12 rfl rfl rfl ?_; vrunV FatU_subst
  exact jU (u14F g sz sa _ _ _) rfl rfl

/-- UW4: block 13, `*to++ = ' '` then `*--to = '\0'` at the same cell: user_args gains P's NUL, r := 0, then block 14. -/
theorem u13T (sz sa : BitVec 64) (hsz : sa.toNat ≤ Lu) (t o r : Int) (fl : Bool) (P : List Nat) (hP : (P.length : Int) = t)
    (h0 : 0 ≤ t) (ht : t < sa.toNat) : TV fr ua Lf Lu ff vT (put ua (P ++ [0]) fu) 13 sz sa t o r fl (put ua P fu) := by
  unfold TV; refine goU 13 rfl rfl rfl ?_
  have hput : put ua (P ++ [0]) fu = Function.update (put ua P fu) (ua + t) ((0 : Nat) : Int) := put_snoc ua P fu 0 hP
  by_cases ht0 : t = 0
  · subst ht0; vrunV FatU_subst
    refine jU (pre_conseq (fun σ h => ?_) (u14T (put ua (P ++ [0]) fu) sz sa _ _)) rfl rfl
    obtain ⟨σ1, σ2, hd, he, h1, h2⟩ := h
    refine ⟨σ1, σ2, hd, he, h1, ?_⟩
    rw [hput]
    convert h2 using 2
    funext a; simp only [Function.update_apply]; split_ifs <;> first | rfl | omega
  · vrunV FatU_subst
    refine jU (pre_conseq (fun σ h => ?_) (u14T (put ua (P ++ [0]) fu) sz sa _ _)) rfl rfl
    obtain ⟨σ1, σ2, hd, he, h1, h2⟩ := h
    refine ⟨σ1, σ2, hd, he, h1, ?_⟩
    rw [hput]
    convert h2 using 2
    funext a; simp only [Function.update_apply]; split_ifs <;> first | rfl | omega

/-- Block 11 when U < D: the room check passes (its NULL arm is the contradiction t = D), then block 13. -/
theorem u11T (sz sa : BitVec 64) (hsz : sa.toNat ≤ Lu) (t o r : Int) (fl : Bool) (P : List Nat) (hP : (P.length : Int) = t)
    (h0 : 0 ≤ t) (ht : t < sa.toNat) : TV fr ua Lf Lu ff vT (put ua (P ++ [0]) fu) 11 sz sa t o r fl (put ua P fu) := by
  unfold TV; refine goU 11 rfl rfl rfl ?_; vrunV FatU_subst
  refine ite_cases rfl rfl (fun hc => ?_) (fun _ => ?_)
  · exfalso; have := room_ge h0 (by omega) hc; omega
  · exact jU (u13T sz sa hsz t o r fl P hP h0 ht) rfl rfl

/-- Block 11 when t = D: the room check fails (its success arm is the contradiction t < D), then block 12, NULL. -/
theorem u11F (g : Int → Int) (sz sa : BitVec 64) (t o r : Int) (fl : Bool) (h0 : 0 ≤ t) (ht : t = sa.toNat) :
    TV fr ua Lf Lu ff vF g 11 sz sa t o r fl g := by
  unfold TV; refine goU 11 rfl rfl rfl ?_; vrunV FatU_subst
  refine ite_cases rfl rfl (fun _ => ?_) (fun hc => ?_)
  · exact jU (u12F g sz sa _ _ _ _) rfl rfl
  · exfalso; have := room_lt h0 (by omega) hc; omega

/-- Block 0: size.addr := size, to := user_args, from.addr := from, then V1's loop at (0, 0, []). -/
theorem u0V (v0 : Atom₂) (hU : Int → Int) (size : Int) (hsz : (BitVec.ofInt 64 size).toNat ≤ Lu) (hL0 : 0 ≤ L)
    (hLL : L < (Lf : Int)) (hLz : BitVec.ofInt 8 (ff (fr + L)) = 0) (hLn : NoZ fr ff L)
    (H9 : H9V fr ua Lf Lu ff fu L v0 hU (BitVec.ofInt 64 size) (BitVec.ofInt 64 size) 0 false)
    (H11 : H11V fr ua Lf Lu ff fu L v0 hU (BitVec.ofInt 64 size) (BitVec.ofInt 64 size) 0 false)
    (sa : BitVec 64) (t o r : Int) (fl : Bool) : TV fr ua Lf Lu ff v0 hU 0 (BitVec.ofInt 64 size) sa t o r fl fu := by
  unfold TV; refine goU 0 rfl rfl rfl ?_; vrunV FatU_subst
  have H := u1V (BitVec.ofInt 64 size) (BitVec.ofInt 64 size) hsz hL0 hLL hLz hLn 0 false H9 H11 _ 0 0 [] rfl
    (Int.le_refl 0) hL0 (Int.le_refl 0) rfl (by omega) rfl
  rw [put_nil] at H
  exact jU H rfl rfl

end

/-- UW1: THE VALUE of sudo's fixed unescape loop (narrowed), over T's unmodified `--movechk` term. -/
theorem unesc_fixed_value (ua fr size : Int) (Lu Lf : Nat) (fu ff : Int → Int) (L : Int)
    (hsz : (BitVec.ofInt 64 size).toNat ≤ Lu) (hL0 : 0 ≤ L) (hLL : L < (Lf : Int))
    (hLz : BitVec.ofInt 8 (ff (fr + L)) = 0) (hLn : NoZ fr ff L) :
    Triple (RegionAt fr Lf ff ∗ RegionAt ua Lu fu) (eUnescFixed ua size fr)
      (PostV fr ua Lf Lu ff (vOf (allU fr ff L) (BitVec.ofInt 64 size).toNat)
        (hOf ua fu (allU fr ff L) (BitVec.ofInt 64 size).toNat)) := by
  rw [eUnescFixed_eq]
  vrunV FatU_subst
  by_cases hUD : (allU fr ff L).length < (BitVec.ofInt 64 size).toNat
  · simp only [vOf, hOf, if_pos hUD]
    refine jU (u0V vT (put ua (allU fr ff L ++ [0]) fu) size hsz hL0 hLL hLz hLn ?_ ?_ _ _ _ _ _) rfl rfl
    · -- UW2: NULL in the loop cannot happen: P ++ q = allU, q ≠ [], |P| = D would give U > D
      intro t o P q hP ht hq happ
      exfalso
      have hl := congrArg List.length happ
      rw [List.length_append] at hl
      have hq1 : 0 < q.length := List.length_pos_iff.mpr hq
      omega
    · intro t hUt ht
      exact u11T _ _ hsz t _ 0 false (allU fr ff L) hUt (by omega) (by omega)
  · simp only [vOf, hOf, if_neg hUD]
    refine jU (u0V vF (put ua ((allU fr ff L).take (BitVec.ofInt 64 size).toNat) fu) size hsz hL0 hLL hLz hLn ?_ ?_
      _ _ _ _ _) rfl rfl
    · -- UW3: NULL in the loop has written exactly the first D bytes
      intro t o P q hP ht hq happ
      have hD : (BitVec.ofInt 64 size).toNat = P.length := by omega
      have hPt : (allU fr ff L).take (BitVec.ofInt 64 size).toNat = P := by
        rw [← happ, hD, List.take_left]
      rw [hPt]
      exact u9F _ _ _ _ _ _ _
    · -- after the loop, t = U = D: NULL, and take D is the whole output
      intro t hUt ht
      have htake : (allU fr ff L).take (BitVec.ofInt 64 size).toNat = allU fr ff L :=
        List.take_of_length_le (by omega)
      rw [htake]
      exact u11F _ _ _ t _ 0 false (by omega) (by omega)

end Brownfield.SU

#print axioms Brownfield.SU.u13T
#print axioms Brownfield.SU.unesc_fixed_value
