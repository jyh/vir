/-
  STATUS-vir row 831 step A (declared probe, NOT of record): by the INTERPRETER only, at the W twin's statement store σw and
  layout layUw (X86WitUw, row 830): the word machine's step count from the main code with the eight argument words in Γ's order
  (s2, 2, s1, 2, call, 4, NewArgv, 4), whether it stops at `done`, and `okRun layUw tbl n s0Uw` at n = 872, 873, 900 and 1000.
  Step M (bf-925) counted 872 steps at a probe-local store with the same contents; this reads the statement's own start state.
  DECLARED (the helm's condition, @130,049,419): under --in-tag the caller's pointer array holds TAGS, not addresses.
-/
import Brownfield.S2B.X86WitUwRun
import Brownfield.S2B.WRunOk

namespace Brownfield.WUwC
open VIRC VIRL1 VIRL2 Brownfield Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB Brownfield.S2BX Brownfield.S2BUw
  Brownfield.WRD

def s0Uw : WSt × WMem :=
  (.run (lower2T Γuw eTyUw []).1
    [scaleLay a2w, BitVec.ofNat 64 2, scaleLay a1w, BitVec.ofNat 64 2, scaleLay aCw, BitVec.ofNat 64 LcUw,
     scaleLay aNw, BitVec.ofNat 64 4] [], scaleMem (σw ⊎ Store.empty))

/-- Word-machine steps until no step (tail-recursive): the count, whether it stopped within the fuel, and at `done`. -/
def countW (tbl : Table) : Nat → WSt × WMem → Nat → Nat × Bool × Bool
  | 0, _, k => (k, false, false)
  | n + 1, s, k => match stepW tbl s with
    | some s' => countW tbl n s' (k + 1)
    | none => (k, true, match s.1 with | .done _ => true | _ => false)

end Brownfield.WUwC

open Brownfield.WUwC VIRC Brownfield.S2BX Brownfield.S2BS in
#eval countW (lower2T Γuw eTyUw []).2 20000000 s0Uw 0

open Brownfield.WUwC VIRC Brownfield.S2BX Brownfield.S2BS Brownfield.S2BUw Brownfield.WRD in
#eval (okRun layUw (lower2T Γuw eTyUw []).2 872 s0Uw,
       okRun layUw (lower2T Γuw eTyUw []).2 873 s0Uw,
       okRun layUw (lower2T Γuw eTyUw []).2 900 s0Uw,
       okRun layUw (lower2T Γuw eTyUw []).2 1000 s0Uw)
