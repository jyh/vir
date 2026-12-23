/-
  STATUS-vir row 823 S3b-1 (PREDICTIONS-UNESC-W-S3B1; written BY HAND): the OUTER copy loop of sudo 1.9.5p2's set_cmnd W twin,
  D6's d13V and d1V (Brownfield/GreenUnescD6CvJV2.lean) over W's two DIFF blocks (PRICE-UNESC-W-0B ADDENDUM 1):
  - `w23V` (D6's d13V): block 23 (while.end42) the room check, NULL at t = D (block 24) or block 25 `*to++ = ' '` and block 26
    (for.inc52) `av++` with av's probe on NewArgv; from is NOT stepped (the next argument starts at offset 0 of its own region);
  - `w11V` (D6's d1V): block 11 (for.cond5) loads NewArgv[av] into from's TAG (from := 0) and tests it; by induction on the tags
    NewArgv holds from av on (`TagsAt`): tag 1 runs S2's inner loop on s1 (`w13V1`), tag 2 on s2 (`w13V2`), each then
    `w23V`; the zero after the last tag ends at block 27 (`w27V`). The invariant is D6's with `joinW` (UnescWSpec) for `joinS`.
  The test at block 11 is decided by the cell's value in context (`fa (NewArgv + av)`, the form the load leaves).
  DECLARED: under --in-tag the caller's pointer array holds TAGS (0 NULL, j the caller's string s_j), not addresses, so
  the program is not byte-for-byte sudo's caller.
-/
import Brownfield.GreenUnescWJV2a
import Brownfield.UnescWSpec

namespace Brownfield.WV
open VIRC VIRL1 VIRL2
open Brownfield.SU (PostV unesc bsR put put_snoc put_nil room_ge room_lt vT vF)
open Brownfield.SD (hOfP vOfP NoZr)

/-- NewArgv's cells from av on hold the tags ts (each 1 or 2), then a zero. -/
def TagsAt (NewArgv : Int) (fa : Int → Int) : Int → List Int → Prop
  | av, [] => fa (NewArgv + av) = 0
  | av, t :: ts => fa (NewArgv + av) = t ∧ (t = 1 ∨ t = 2) ∧ TagsAt NewArgv fa (av + 1) ts

section
variable {NewArgv call s1 s2 : Int} {La Lc L1 L2 : Nat} {fa f1 f2 fu : Int → Int} {S : List Nat}

/-- Block 23 (while.end42): the room check; NULL at t = D (block 24, the NULL lemma with q = 32 :: rest), or `*to++ = ' '` (25)
  and for.inc52 (26): av + 1, with av's probe on NewArgv, back to block 11 with P extended by the space (H1). -/
theorem w23V (sa d7 : BitVec 64) (hsz : sa.toNat ≤ Lc) (av tg : Int) (ha0 : 0 ≤ av) (haL : av < (La : Int))
    (t o r : Int) (fl : Bool) (P rest : List Nat)
    (hP : (P.length : Int) = t) (h0 : 0 ≤ t) (ht : t ≤ sa.toNat) (hall : P ++ (32 :: rest) = S)
    (H1 : t < sa.toNat → TVwg NewArgv call s1 s2 La Lc L1 L2 fa f1 f2 (vOfP S sa.toNat) (hOfP call fu S sa.toNat) 11 sa d7
      (av + 1) tg (t + 1) o r fl (put call (P ++ [32]) fu)) :
    TVwg NewArgv call s1 s2 La Lc L1 L2 fa f1 f2 (vOfP S sa.toNat) (hOfP call fu S sa.toNat) 23 sa d7 av tg t o r fl
      (put call P fu) := by
  unfold TVwg TWv; refine goWv 23 rfl rfl rfl ?_; vrunVW4 FatWv_subst
  refine ite_cases rfl rfl (fun hc => ?_) (fun hc => ?_)
  · exact jWv (nullW 24 sa d7 av tg t o r fl (fun g => w24V g sa d7 av tg t o r fl) P _ (List.cons_ne_nil _ _) hall hP
      (room_ge h0 ht hc)) rfl rfl
  · have htl : t < sa.toNat := room_lt h0 ht hc
    refine goWv 25 rfl rfl rfl ?_; vrunVW4 FatWv_subst
    refine goWv 26 rfl rfl rfl ?_; vrunVW4 FatWv_subst
    have H := H1 htl
    rw [put_snoc call P fu 32 hP] at H
    exact jWv H rfl rfl

/-- The outer loop at block 11 (for.cond5), by induction on the tags ts NewArgv holds from av on. The invariant (D6's d1V with
  joinW): P ++ joinW … ts = S, |P| = t, 0 ≤ t ≤ D, and t ≥ 1 once ts = []; from's offset and tag on entry are any (block 11
  sets both). -/
theorem w11V (sa d7 : BitVec 64) (hsz : sa.toNat ≤ Lc)
    (hbyte1 : ∀ j, 0 ≤ j → j < (L1 : Int) → 0 ≤ f1 (s1 + j) ∧ f1 (s1 + j) ≤ 255)
    (hbyte2 : ∀ j, 0 ≤ j → j < (L2 : Int) → 0 ≤ f2 (s2 + j) ∧ f2 (s2 + j) ≤ 255)
    (z1 z2 : Int) (hz1 : 0 ≤ z1) (hz1L : z1 < (L1 : Int)) (hzz1 : BitVec.ofInt 8 (f1 (s1 + z1)) = 0)
    (hnz1 : NoZr s1 f1 0 z1)
    (hz2 : 0 ≤ z2) (hz2L : z2 < (L2 : Int)) (hzz2 : BitVec.ofInt 8 (f2 (s2 + z2)) = 0) (hnz2 : NoZr s2 f2 0 z2)
    (r : Int) (fl : Bool) :
    ∀ (ts : List Int) (av tg t o : Int) (P : List Nat), TagsAt NewArgv fa av ts → 0 ≤ av →
      av + ts.length < (La : Int) → (P.length : Int) = t → 0 ≤ t → t ≤ sa.toNat → (ts = [] → 1 ≤ t) →
      P ++ joinW s1 s2 f1 f2 z1 z2 ts = S →
      TVwg NewArgv call s1 s2 La Lc L1 L2 fa f1 f2 (vOfP S sa.toNat) (hOfP call fu S sa.toNat) 11 sa d7 av tg t o r fl
        (put call P fu) := by
  intro ts
  induction ts with
  | nil =>
    intro av tg t o P hT ha0 haL hP ht0 htD h1 hall
    have hfa : fa (NewArgv + av) = 0 := hT
    have hPS : P = S := by simpa [joinW] using hall
    rw [← hPS]
    have hle : P.length ≤ sa.toNat := by omega
    simp only [vOfP, hOfP, if_pos hle]
    unfold TVwg TWv; refine goWv 11 rfl rfl rfl ?_; vrunVW4 FatWv_subst
    exact jWv (w27V sa d7 av _ hsz t 0 r fl P hP (h1 rfl) htD) rfl rfl
  | cons tg0 ts' ih =>
    intro av tg t o P hT ha0 haL hP ht0 htD _ hall
    obtain ⟨hfa, htg, hT'⟩ := hT
    simp only [List.length_cons] at haL
    simp only [joinW] at hall
    rcases htg with rfl | rfl
    · -- tag 1: the argument is s1's bytes before z1
      have harg : argW s1 s2 f1 f2 z1 z2 1 = bsR s1 f1 z1 0 := by simp [argW]
      rw [harg] at hall
      have H21 : H21w1 NewArgv call s1 s2 La Lc L1 L2 fa f1 f2 fu S (vOfP S sa.toNat) (hOfP call fu S sa.toNat) sa d7 av r
          fl :=
        fun t' o' P' q hP' ht' hq happ =>
          nullW 21 sa d7 av 1 t' o' r fl (fun g => w21V g sa d7 av 1 t' o' r fl) P' q hq happ hP' ht'
      have H23 : ∀ (t' : Int) (P' : List Nat), (P'.length : Int) = t' → t' ≤ sa.toNat →
          P' ++ (32 :: joinW s1 s2 f1 f2 z1 z2 ts') = S →
          TVw1 NewArgv call s1 s2 La Lc L1 L2 fa f1 f2 (vOfP S sa.toNat) (hOfP call fu S sa.toNat) 23 sa d7 av t' z1 r fl
            (put call P' fu) :=
        fun t' P' hP' ht' happ => w23V sa d7 hsz av 1 ha0 (by omega) t' z1 r fl P' _ hP' (by omega) ht' happ
          (fun htl => ih (av + 1) 1 (t' + 1) z1 (P' ++ [32]) hT' (by omega) (by omega) (by simp; omega) (by omega)
            (by omega) (fun _ => by omega) (by rw [List.append_assoc, List.singleton_append]; exact happ))
      unfold TVwg TWv; refine goWv 11 rfl rfl rfl ?_; vrunVW4 FatWv_subst
      refine goWv 12 rfl rfl rfl ?_; vrunVW4 FatWv_subst
      rw [hfa]
      exact jWv (w13V1 sa d7 av hsz hbyte1 0 z1 (Int.le_refl 0) hz1L hzz1 hnz1 _ r fl H21 H23 _ t 0 P rfl
        (Int.le_refl 0) hz1 ht0 hP htD hall) rfl rfl
    · -- tag 2: the argument is s2's bytes before z2
      have harg : argW s1 s2 f1 f2 z1 z2 2 = bsR s2 f2 z2 0 := by simp [argW]
      rw [harg] at hall
      have H21 : H21w2 NewArgv call s1 s2 La Lc L1 L2 fa f1 f2 fu S (vOfP S sa.toNat) (hOfP call fu S sa.toNat) sa d7 av r
          fl :=
        fun t' o' P' q hP' ht' hq happ =>
          nullW 21 sa d7 av 2 t' o' r fl (fun g => w21V g sa d7 av 2 t' o' r fl) P' q hq happ hP' ht'
      have H23 : ∀ (t' : Int) (P' : List Nat), (P'.length : Int) = t' → t' ≤ sa.toNat →
          P' ++ (32 :: joinW s1 s2 f1 f2 z1 z2 ts') = S →
          TVw2 NewArgv call s1 s2 La Lc L1 L2 fa f1 f2 (vOfP S sa.toNat) (hOfP call fu S sa.toNat) 23 sa d7 av t' z2 r fl
            (put call P' fu) :=
        fun t' P' hP' ht' happ => w23V sa d7 hsz av 2 ha0 (by omega) t' z2 r fl P' _ hP' (by omega) ht' happ
          (fun htl => ih (av + 1) 2 (t' + 1) z2 (P' ++ [32]) hT' (by omega) (by omega) (by simp; omega) (by omega)
            (by omega) (fun _ => by omega) (by rw [List.append_assoc, List.singleton_append]; exact happ))
      unfold TVwg TWv; refine goWv 11 rfl rfl rfl ?_; vrunVW4 FatWv_subst
      refine goWv 12 rfl rfl rfl ?_; vrunVW4 FatWv_subst
      rw [hfa]
      exact jWv (w13V2 sa d7 av hsz hbyte2 0 z2 (Int.le_refl 0) hz2L hzz2 hnz2 _ r fl H21 H23 _ t 0 P rfl
        (Int.le_refl 0) hz2 ht0 hP htD hall) rfl rfl

end

end Brownfield.WV

#print axioms Brownfield.WV.w23V
#print axioms Brownfield.WV.w11V
