/-
  STATUS-vir row 811 (the walk, (a) of PRICE-CARES-WHOLE-X86-WITNESS-REST), step 1 (declared probe, NOT of record): by the
  INTERPRETER only, at the statement's store σ4 and layout lay4 (X86WitW4): the word machine's step count from the main code with
  the eight argument words in Γ's order, and `okRun lay4 tbl n s0` at n = 1900, 2000 and 4000.
-/
import Brownfield.S2B.X86WitW4
import Brownfield.S2B.WRunOk

namespace Brownfield.WW4
open VIRC VIRL1 VIRL2 Brownfield Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB Brownfield.S2BX Brownfield.S2BW4
  Brownfield.WRD

def s0W4 : WSt × WMem :=
  (.run (lower2T Γwj (eTyWj 1 1 4660 1 0) []).1
    [scaleLay c4, BitVec.ofNat 64 Lc4, scaleLay l4, BitVec.ofNat 64 1, scaleLay b4, BitVec.ofNat 64 1,
     scaleLay p0Z, BitVec.ofNat 64 2] [], scaleMem (σ4 ⊎ Store.empty))

/-- Word-machine steps until no step (tail-recursive): the count, and whether it stopped within the fuel. -/
def countW (tbl : Table) : Nat → WSt × WMem → Nat → Nat × Bool
  | 0, _, k => (k, false)
  | n + 1, s, k => match stepW tbl s with
    | some s' => countW tbl n s' (k + 1)
    | none => (k, true)

end Brownfield.WW4

open Brownfield.WW4 VIRC Brownfield.S2BX Brownfield.S2BS in
#eval countW (lower2T Γwj (eTyWj 1 1 4660 1 0) []).2 20000000 s0W4 0

open Brownfield.WW4 VIRC Brownfield.S2BX Brownfield.S2BS Brownfield.S2BW4 Brownfield.WRD in
#eval (okRun lay4 (lower2T Γwj (eTyWj 1 1 4660 1 0) []).2 1900 s0W4,
       okRun lay4 (lower2T Γwj (eTyWj 1 1 4660 1 0) []).2 2000 s0W4,
       okRun lay4 (lower2T Γwj (eTyWj 1 1 4660 1 0) []).2 4000 s0W4)
