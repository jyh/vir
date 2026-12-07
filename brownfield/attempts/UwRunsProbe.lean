/-
  STATUS-vir row 830 (PRICE-UNESC-W-X86-WITNESS step M; declared probe, NOT of record): sudo set_cmnd's FIXED W twin at the
  instance the price recommends: ts = [1, 2], s1 = "a", s2 = "b". NewArgv (4 cells at 0x0C000000: 0, 1, 2, 0), call (the heap
  capability, sizeW = 4 cells at 0x0D000000), s1 (2 cells at 0x0E000000: 97, 0), s2 (2 cells at 0x0F000000: 98, 0).
  By the INTERPRETER only (no kernel): (1) the source run's step count to its stop and whether it stops at a `ret`, and call's
  four cells at that stop (the post says "a b" NUL-ended: 97, 32, 98, 0); (2) the word machine's step count from the main code,
  with the four caps' words in Γ's order, and whether it stops at `done`.
  DECLARED (the helm's condition, @130,049,419): under --in-tag the caller's pointer array holds TAGS, not addresses.
-/
import Brownfield.S2B.X86WitAdj
import Brownfield.S2B.X86OutUw

namespace Brownfield.URP
open VIRC VIRL1 VIRL2 Brownfield Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB Brownfield.WRD Brownfield.S2BX

def aN : Int := 0x0C000000
def aC : Int := 0x0D000000
def a1 : Int := 0x0E000000
def a2 : Int := 0x0F000000

def σN : Store := ⟨((Store.fill ∅ aN 0 4).insert (aN + 1) 1).insert (aN + 2) 2, Finmap.singleton (β := fun _ : Int => Nat) aN 4⟩
def σC : Store := ⟨Store.fill ∅ aC 0 4, Finmap.singleton (β := fun _ : Int => Nat) aC 4⟩
def σ1 : Store := ⟨(Store.fill ∅ a1 0 2).insert a1 97, Finmap.singleton (β := fun _ : Int => Nat) a1 2⟩
def σ2 : Store := ⟨(Store.fill ∅ a2 0 2).insert a2 98, Finmap.singleton (β := fun _ : Int => Nat) a2 2⟩
def σU : Store := σN ⊎ (σC ⊎ (σ1 ⊎ σ2))

def cfg0 : Config :=
  (instL 0 [.const (.cap a2), .const (.cap a1), .const (.cap aC), .const (.cap aN)] eTyUw, σU)

/-- Source steps until no step (tail-recursive): the count, whether the stop is a `ret`, and the stop's call cells. -/
def countSrc : Nat → Config → Nat → Nat × Bool × List (Option Int)
  | 0, c, k => (k, false, (List.range 4).map fun i => c.2.H.lookup (aC + i))
  | n + 1, c, k => match stepFn₂ c.1 c.2 with
    | some c' => countSrc n c' (k + 1)
    | none => (k, (match c.1 with | .ret _ => true | _ => false), (List.range 4).map fun i => c.2.H.lookup (aC + i))

def s0 : WSt × WMem :=
  (.run (lower2T Γuw eTyUw []).1
    [scaleLay a2, BitVec.ofNat 64 2, scaleLay a1, BitVec.ofNat 64 2, scaleLay aC, BitVec.ofNat 64 4,
     scaleLay aN, BitVec.ofNat 64 4] [], scaleMem σU)

/-- Word-machine steps until no step (tail-recursive): the count, whether it stopped within the fuel, and at `done`. -/
def countW (tbl : Table) : Nat → WSt × WMem → Nat → Nat × Bool × Bool
  | 0, _, k => (k, false, false)
  | n + 1, s, k => match stepW tbl s with
    | some s' => countW tbl n s' (k + 1)
    | none => (k, true, match s.1 with | .done _ => true | _ => false)

end Brownfield.URP

open Brownfield.URP in
#eval countSrc 2000000 cfg0 0

open Brownfield.URP VIRC Brownfield.S2BS in
#eval countW (lower2T Γuw eTyUw []).2 20000000 s0 0
