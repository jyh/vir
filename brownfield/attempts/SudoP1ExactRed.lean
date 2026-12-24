/-
  row 1061: the reds for Brownfield/SudoP1Exact.lean (PREDICTIONS-SUDO-P1-EXACT, XP7). Each must be REFUSED, with one error of its own.
-/
import Brownfield.SudoP1Exact

namespace Brownfield.SP1
open VIRC VIRL1 VIRL2
open Brownfield.SU (bsR byt isSp)
open Brownfield.SD (Seg joinS)
open Brownfield.SR (wst byteF)
open Brownfield.SRD (bV1 bV2 kV1 kV2 LuV1 zsV2 preV1 segV2)

-- XR1: a text that just fits would not be safe.
example (ua fr size k : Int) (Lu Lf : Nat) (fu ff : Int → Int) (hk : (BitVec.ofInt 64 k).toNat ≠ 0) (σ : Store) (hσ : (RegionAt fr Lf ff ∗ RegionAt ua Lu fu) σ) (hw : Store.WF σ) :
    (∀ c, Steps₂ (eUnescPackedP1 ua size fr k, σ) c → ¬ Faults c) ↔ ∃ S, p1Out (bsR fr ff Lf 0) (BitVec.ofInt 64 k).toNat = some S ∧ S.length < Lu :=
  p1_safe_iff ua fr size k Lu Lf fu ff hk σ hσ hw

-- XR2: an escaped NUL that ends its argument.
example (r : List Nat) (k : Nat) : p1Out (92 :: 0 :: r) (k + 1) = (p1Out r k).map (fun s => 0 :: 32 :: s) :=
  p1Out_esc (by decide) r k

-- XR3: the door of block 9 at the last cell of `user_args`, where there is room.
example {fr ua : Int} {Lf Lu : Nat} {ff g : Int → Int} {sz kk sa ka : BitVec 64} {t o : Int} (h0 : 0 ≤ t) (ho : 0 ≤ o) (hoL : o < Lf) (h : t = (Lu : Int) - 1) :
    TQ.flt fr ua Lf Lu ff (Behind2 fr ua Lf Lu ff) 9 sz kk sa ka t o g :=
  out9 h0 ho hoL (by omega)

-- XR4: "safe if and only if nothing hits the bug and the right text fits", where bytes lie behind the arguments: V2 with ten cells is safe, and hits the bug.
example (σ : Store) (hσ : (RegionAt 0 bV2.length (byteF bV2) ∗ RegionAt bV2.length 10 (fun _ => 0)) σ) (hw : Store.WF σ) :
    (∀ c, Steps₂ (eUnescPackedP1 bV2.length 10 0 kV2, σ) c → ¬ Faults c) ↔ NoBug 0 (byteF bV2) 0 zsV2 ∧ (joinS 0 (byteF bV2) 0 zsV2).length ≤ 10 :=
  p1_exact_iff bV2.length 0 10 kV2 10 bV2.length (fun _ => 0) (byteF bV2) zsV2 (by decide) (by decide) segV2 σ hσ hw
    (by decide)

-- XR5: a safe run of V1.
example : ∀ c, Steps₂ (eUnescPackedP1 bV1.length LuV1 0 kV1, wst bV1 LuV1) c → ¬ Faults c :=
  (p1_safe_iff bV1.length 0 LuV1 kV1 LuV1 bV1.length (fun _ => 0) (byteF bV1) (by decide) _ preV1.1 preV1.2).2 ⟨[],
    by decide +kernel, by decide⟩

end Brownfield.SP1
