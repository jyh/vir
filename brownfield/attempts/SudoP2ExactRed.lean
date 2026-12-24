/-
  row 1071: the reds for Brownfield/SudoP2Spec.lean and SudoP2Exact.lean (PREDICTIONS-SUDO-P2-EXACT, SZ7). Each must be REFUSED, with one error of its own.
-/
import Brownfield.SudoP2Exact

namespace Brownfield.SP2
open VIRC VIRL1 VIRL2
open Brownfield.SU (bsR byt isSp)
open Brownfield.SD (eUnescPacked)
open Brownfield.SP1 (Behind2)
open Brownfield.SR (wst byteF)
open Brownfield.SRD (bV1 LuV1 preV1)

-- ZR1: the queue row's guess, "safe if and only if `from` holds at least k NULs".
example (ua fr size k : Int) (Lu Lf : Nat) (fu ff : Int → Int) (hk : (BitVec.ofInt 64 k).toNat ≠ 0) (σ : Store) (hσ : (RegionAt fr Lf ff ∗ RegionAt ua Lu fu) σ) (hw : Store.WF σ)
    (hsz : (BitVec.ofInt 64 size).toNat ≤ Lu) :
    (∀ c, Steps₂ (eUnescPacked ua size fr k, σ) c → ¬ Faults c) ↔ (BitVec.ofInt 64 k).toNat ≤ (bsR fr ff Lf 0).count 0 :=
  p2_safe_iff_fits ua fr size k Lu Lf fu ff hk σ hσ hw hsz

-- ZR2: the room that is just enough for what there is, counted as run out.
example (ua fr size k : Int) (Lu Lf : Nat) (fu ff : Int → Int) (hk : (BitVec.ofInt 64 k).toNat ≠ 0) (σ : Store) (hσ : (RegionAt fr Lf ff ∗ RegionAt ua Lu fu) σ) (hw : Store.WF σ)
    (hsz : (BitVec.ofInt 64 size).toNat ≤ Lu) :
    (∀ c, Steps₂ (eUnescPacked ua size fr k, σ) c → ¬ Faults c) ↔
      (BitVec.ofInt 64 k).toNat ≤ (bsR fr ff Lf 0).count 0 ∨ (BitVec.ofInt 64 size).toNat ≤ (p2Out (bsR fr ff Lf 0) (BitVec.ofInt 64 k).toNat).1.length :=
  p2_safe_iff_fits ua fr size k Lu Lf fu ff hk σ hσ hw hsz

-- ZR3: the door of block 12 at the last cell of `user_args`, where there is room.
example {fr ua : Int} {Lf Lu : Nat} {ff g : Int → Int} {sz kk sa ka : BitVec 64} {t o r : Int} {fl : Bool} (h0 : 0 ≤ t) (ho : 0 ≤ o) (hoL : o < Lf) (h : t = (Lu : Int) - 1) :
    TR.flt fr ua Lf Lu ff (Behind2 fr ua Lf Lu ff) 12 sz kk sa ka t o r fl g :=
  out12 h0 ho hoL (by omega)

-- ZR4: the old loop's rule, a backslash that passes over the NUL behind it.
example : p2Out [92, 0, 120, 0, 65, 0] 2 = ([0, 120, 32, 65, 32], true) := by
  decide

-- ZR5: a safe run of k = 3 with four cells, where there are two arguments.
example : ∀ c, Steps₂ (eUnescPacked bV1.length 4 0 3, wst bV1 LuV1) c → ¬ Faults c :=
  (p2_safe_iff_fits bV1.length 0 4 3 LuV1 bV1.length (fun _ => 0) (byteF bV1) (by decide) _ preV1.1 preV1.2 (by decide)).2
    (by decide +kernel)

end Brownfield.SP2
