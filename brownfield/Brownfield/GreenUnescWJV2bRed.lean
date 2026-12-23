/-
  STATUS-vir row 823 S3b-1 (PREDICTIONS-UNESC-W-S3B1; written BY HAND): the RED file. Two single-change mutants of
  GreenUnescWJV2b's lemmas, each red at its final `exact`:
  - `w23V_av`: w23V with H1 at av, not av + 1 (block 26's `av++` dropped from the claim);
  - `w11_end_tag1`: w11V's end case with NewArgv's cell at av holding the tag 1, not the zero (block 11 then goes on to the
    inner loop, not to block 27).
  DECLARED: under --in-tag the caller's pointer array holds TAGS (0 NULL, j the caller's string s_j), not addresses, so
  the program is not byte-for-byte sudo's caller.
-/
import Brownfield.GreenUnescWJV2b

namespace Brownfield.WV
open VIRC VIRL1 VIRL2
open Brownfield.SU (PostV unesc bsR put put_snoc put_nil room_ge room_lt vT vF)
open Brownfield.SD (hOfP vOfP NoZr)

section
variable {NewArgv call s1 s2 : Int} {La Lc L1 L2 : Nat} {fa f1 f2 fu : Int → Int} {S : List Nat}

theorem w23V_av (sa d7 : BitVec 64) (hsz : sa.toNat ≤ Lc) (av tg : Int) (ha0 : 0 ≤ av) (haL : av < (La : Int))
    (t o r : Int) (fl : Bool) (P rest : List Nat)
    (hP : (P.length : Int) = t) (h0 : 0 ≤ t) (ht : t ≤ sa.toNat) (hall : P ++ (32 :: rest) = S)
    (H1 : t < sa.toNat → TVwg NewArgv call s1 s2 La Lc L1 L2 fa f1 f2 (vOfP S sa.toNat) (hOfP call fu S sa.toNat) 11 sa d7
      av tg (t + 1) o r fl (put call (P ++ [32]) fu)) :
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

theorem w11_end_tag1 (sa d7 : BitVec 64) (hsz : sa.toNat ≤ Lc) (av tg t o r : Int) (fl : Bool) (P : List Nat)
    (hfa : fa (NewArgv + av) = 1) (ha0 : 0 ≤ av) (haL : av < (La : Int)) (hP : (P.length : Int) = t) (h1 : 1 ≤ t)
    (htD : t ≤ sa.toNat) :
    TVwg NewArgv call s1 s2 La Lc L1 L2 fa f1 f2 vT (put call (P.dropLast ++ [0]) fu) 11 sa d7 av tg t o r fl
      (put call P fu) := by
  unfold TVwg TWv; refine goWv 11 rfl rfl rfl ?_; vrunVW4 FatWv_subst
  exact jWv (w27V sa d7 av _ hsz t 0 r fl P hP h1 htD) rfl rfl

end

end Brownfield.WV
