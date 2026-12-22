/-
  row 1074: the reds for SudoP2ExactUv.lean, SudoP2ExactUj.lean and their x86 files (PREDICTIONS-SUDO-P2-EXACT-C, UC6). Each must be REFUSED, with one error of its own.
-/
import Brownfield.S2B.X86UvAny
import Brownfield.S2B.X86UjAny

namespace Brownfield.UCR
open VIRC VIRL1 VIRL2
open Brownfield.SU (bsR put vF)
open Brownfield.SP2 (p2Out Safe)
open Brownfield.SR (wst byteF)
open Brownfield.SRD (bV1)

-- UCR1: the plain term's claim, with nothing asked of the cells, used for the hardened term.
example (ua fr size k : Int) (Lu Lf : Nat) (fu ff : Int → Int) (hk : (BitVec.ofInt 64 k).toNat ≠ 0) (σ : Store) (hσ : (RegionAt fr Lf ff ∗ RegionAt ua Lu fu) σ) (hw : Store.WF σ) :
    (∀ c, Steps₂ (UJ.eUj' ua size fr k, σ) c → ¬ Faults c) ↔ Safe (p2Out (bsR fr ff Lf 0) (BitVec.ofInt 64 k).toNat).1 (p2Out (bsR fr ff Lf 0) (BitVec.ofInt 64 k).toNat).2 (BitVec.ofInt 64 size).toNat Lu :=
  UVX.p2v_safe_iff ua fr size k Lu Lf fu ff hk σ hσ hw

-- UCR2: the domain without the runs in which the room runs out first, which return NULL.
example (ua fr size k : Int) (Lu Lf : Nat) (fu ff : Int → Int) (hk : (BitVec.ofInt 64 k).toNat ≠ 0) (σ : Store) (hσ : (RegionAt fr Lf ff ∗ RegionAt ua Lu fu) σ) (hw : Store.WF σ) :
    (∀ c, Steps₂ (UV.eUv' ua size fr k, σ) c → ¬ Faults c) ↔ (p2Out (bsR fr ff Lf 0) (BitVec.ofInt 64 k).toNat).2 = true ∧ (p2Out (bsR fr ff Lf 0) (BitVec.ofInt 64 k).toNat).1.length ≤ Lu :=
  UVX.p2v_safe_iff ua fr size k Lu Lf fu ff hk σ hσ hw

-- UCR3: with NULL, the last of the bytes that fit made a NUL.
example : ∃ a σ', Steps₂ (UV.eUv' bV1.length 3 0 3, wst bV1 3) (.ret a, σ') ∧ Atom.eval a = some vF ∧
    (RegionAt 0 bV1.length (byteF bV1) ∗ RegionAt bV1.length 3 (put bV1.length [92, 32, 0] (fun _ => 0))) σ' :=
  UVX.p2v_short_null

end Brownfield.UCR
