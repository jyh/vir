/-
  row 1064: the reds for SudoP1ExactJ.lean and X86UpjAny.lean (PREDICTIONS-SUDO-P1-EXACT-J, XJ6). Each must be REFUSED, with one error of its own.
-/
import Brownfield.S2B.X86UpjAny

namespace Brownfield.UPJX
open VIRC VIRL1 VIRL2 Brownfield.S2BS
open Brownfield.SL (not_dec_true)
open Brownfield.SU (bsR byt put vT)
open Brownfield.SP1 (p1Out byt_zero)
open Brownfield.UPJ (FatUpj FatUpj_subst goUpj jUpj)

-- XJR1: the step of block 3 with nothing known of the cells: the run stops at the poison head behind the load, which asks whether the cell is a byte.
example {fr ua : Int} {Lf Lu : Nat} {ff g : Int → Int} {Q : Atom₂ → Assn} {sz kk sa ka : BitVec 64} {t o : Int} (ho : 0 ≤ o) (hoL : o < Lf) (h0 : byt fr ff o = 0)
    (H : TQ fr ua Lf Lu ff Q 10 sz kk sa ka t o g) : TQ fr ua Lf Lu ff Q 3 sz kk sa ka t o g := by
  unfold TQ at *; refine goUpj 3 rfl rfl rfl ?_; vrunVJ FatUpj_subst
  refine ite_cases rfl rfl (fun hc => absurd (byt_zero.1 h0) (not_dec_true hc)) (fun _ => ?_)
  exact jUpj H rfl rfl

-- XJR2: the text with its first byte dropped.
example (ua fr size k : Int) (Lu Lf : Nat) (fu ff : Int → Int) (b : Nat) (S : List Nat) (hk : (BitVec.ofInt 64 k).toNat ≠ 0) (hS : p1Out (bsR fr ff Lf 0) (BitVec.ofInt 64 k).toNat = some (b :: S))
    (hL : (b :: S).length ≤ Lu) (hbyte : ∀ j, 0 ≤ j → j < (Lf : Int) → 0 ≤ ff (fr + j) ∧ ff (fr + j) ≤ 255)
    (σ σf : Store) (hP : (RegionAt fr Lf ff ∗ RegionAt ua Lu fu) σ) (hd : Store.Disj σ σf) (hwf : Store.WF (σ ⊎ σf)) (a w : Atom₂) (σ' : Store)
    (hs : Steps₂ (instL 0 [.const (.cap fr), .const (.cap ua)] (eTyUpj size k), σ ⊎ σf) (.ret a, σ')) (hw : Atom.eval a = some w) :
    ∃ σq, Store.Disj σq σf ∧ σ' = σq ⊎ σf ∧ (RegionAt fr Lf ff ∗ RegionAt ua Lu (put ua (S.dropLast ++ [0]) fu)) σq :=
  (Brownfield.S2BXA.p1_typed_any ua fr size k Lu Lf fu ff (b :: S) hk hS hL hbyte σ σf hP hd hwf a w σ' hs hw).2

end Brownfield.UPJX
