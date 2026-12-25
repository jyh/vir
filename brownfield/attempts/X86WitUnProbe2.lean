/-
  STATUS-vir row 744 step 4, a second MEASUREMENT before its pin: bf-568's four source-fact checks failed on unresolved names
  (`joinS`, `allU`, `Seg`, `NoBug` live in Brownfield.SD / SU / SP1) and never ran. Here, with the family's own opens, the
  source facts at fr = p0Z ("a"), Lf = 2, zs = [1], size = 4, L = 1, Lu = 16, in the forms the object would use: `Seg` and
  `NoBug` unfolded by their equations (no Decidable instance; `NoZr` quantifies over all of Int), the rest by `decide`.
-/
import Brownfield.S2B.X86WitSt
import Brownfield.S2B.Item5X86Up
import Brownfield.S2B.X86Mv
import Brownfield.S2B.X86MvV

namespace Brownfield.SCV
open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB Brownfield.S2BX
open Brownfield.SD (Seg joinS)
open Brownfield.SU (allU)
open Brownfield.SP1 (NoBug)

theorem tSeg : Seg p0Z 2 fnZ 0 [1] := by
  simp only [Seg]
  exact ⟨by decide, by decide, hzeroZ, fun j h0 h1 => by
    have hj : j = 0 := by omega
    subst hj
    decide, trivial⟩

theorem tNoBug : NoBug p0Z fnZ 0 [1] := by
  simp only [NoBug]
  exact ⟨by decide, trivial⟩

theorem tSD : (joinS p0Z fnZ 0 [1]).length ≤ (BitVec.ofInt 64 4).toNat := by decide

theorem tU : ((allU p0Z fnZ 1).length : Int) + 1 ≤ ((16 : Nat) : Int) := by decide

theorem tzc : ∃ k : Int, 0 ≤ k ∧ k < ((2 : Nat) : Int) ∧ BitVec.ofInt 8 (fnZ (p0Z + k)) = 0 ∧ k + 1 ≤ ((16 : Nat) : Int) :=
  ⟨1, by decide, by decide, hzeroZ, by decide⟩

theorem tk : (BitVec.ofInt 64 1).toNat = ([1] : List Int).length := by decide

theorem tne : ([1] : List Int) ≠ [] := by decide

theorem tsz : (BitVec.ofInt 64 4).toNat ≤ 16 := by decide

end Brownfield.SCV

#print axioms Brownfield.SCV.tSeg
#print axioms Brownfield.SCV.tNoBug
#print axioms Brownfield.SCV.tSD
#print axioms Brownfield.SCV.tU
