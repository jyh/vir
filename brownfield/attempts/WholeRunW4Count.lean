/-
  STATUS-vir row 807 (c), step 1 (declared probe, NOT of record): the whole of c-ares at `eTyWj 1 1 4660 1 0` on "a" with the
  STATEMENT's store σ4 (X86WitW4: call = 19 cells, z + 18). Row 807 step 1 counted with a 64-cell call region. By the
  INTERPRETER only (no kernel): (1) the source run's step count to its stop, and whether it stops at a `ret`; (2) whether
  `run₂ n` ends at a `ret` whose atom evaluates, at n = the count and at the fuel the kernel route would take.
-/
import Brownfield.S2B.X86WitW4

namespace Brownfield.WR4
open VIRC VIRL1 VIRL2 Brownfield Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB Brownfield.S2BX Brownfield.S2BW4

def cfg4 : Config :=
  (instL 0 [.const (.cap c4), .const (.cap l4), .const (.cap b4), .const (.cap p0Z)] (eTyWj 1 1 4660 1 0), σ4 ⊎ Store.empty)

/-- Source steps until no step (tail-recursive): the count, and whether the stop is a `ret`. -/
def countSrc : Nat → Config → Nat → Nat × Bool
  | 0, _, k => (k, false)
  | n + 1, c, k => match stepFn₂ c.1 c.2 with
    | some c' => countSrc n c' (k + 1)
    | none => (k, match c.1 with | .ret _ => true | _ => false)

/-- `run₂ n cfg4` ends at a `ret` whose atom evaluates. -/
def endOK (n : Nat) : Bool := match (run₂ n cfg4).1 with
  | .ret a => (Atom.eval a).isSome
  | _ => false

end Brownfield.WR4

open Brownfield.WR4 in
#eval countSrc 2000000 cfg4 0

open Brownfield.WR4 in
#eval (endOK 1700, endOK 2000, endOK 4000)
