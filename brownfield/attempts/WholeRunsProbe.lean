/-
  STATUS-vir row 807 (PRICE-CARES-WHOLE-X86-WITNESS-REST, step 1; declared probe, NOT of record): the whole of c-ares at
  `eTyWj 1 1 4660 1 0` (max_udp_size = 0: no OPT path) on the name "a" (X86WitZv's σZ at p0Z, cells 97 and 0) with three more
  regions: call (the heap capability, 64 cells at 0x0D000000), bufp (1 cell at 0x0E000000), buflenp (1 cell at 0x0F000000).
  By the INTERPRETER only (no kernel): (1) the source run's step count to its stop and whether it stops at a `ret`;
  (2) the word machine's step count from the main code, with the four caps' words in Γ's order.
-/
import Brownfield.S2B.X86WitAdj
import Brownfield.S2B.X86Wj

namespace Brownfield.WRP
open VIRC VIRL1 VIRL2 Brownfield Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB Brownfield.WRD Brownfield.S2BX
  Brownfield.S2BXJ

def cW : Int := 0x0D000000
def bW : Int := 0x0E000000
def lW : Int := 0x0F000000

def σC : Store := ⟨Store.fill ∅ cW 0 64, Finmap.singleton (β := fun _ : Int => Nat) cW 64⟩
def σB : Store := ⟨Store.fill ∅ bW 0 1, Finmap.singleton (β := fun _ : Int => Nat) bW 1⟩
def σL : Store := ⟨Store.fill ∅ lW 0 1, Finmap.singleton (β := fun _ : Int => Nat) lW 1⟩
def σ4 : Store := σZ ⊎ σC ⊎ σB ⊎ σL

def cfg0 : Config :=
  (instL 0 [.const (.cap cW), .const (.cap lW), .const (.cap bW), .const (.cap p0Z)] (eTyWj 1 1 4660 1 0), σ4)

/-- Source steps until no step (tail-recursive): the count, and whether the stop is a `ret`. -/
def countSrc : Nat → Config → Nat → Nat × Bool
  | 0, _, k => (k, false)
  | n + 1, c, k => match stepFn₂ c.1 c.2 with
    | some c' => countSrc n c' (k + 1)
    | none => (k, match c.1 with | .ret _ => true | _ => false)

def s0 : WSt × WMem :=
  (.run (lower2T Γwj (eTyWj 1 1 4660 1 0) []).1
    [scaleLay cW, BitVec.ofNat 64 64, scaleLay lW, BitVec.ofNat 64 1, scaleLay bW, BitVec.ofNat 64 1,
     scaleLay p0Z, BitVec.ofNat 64 2] [], scaleMem σ4)

/-- Word-machine steps until no step (tail-recursive): the count, and whether it stopped within the fuel. -/
def countW (tbl : Table) : Nat → WSt × WMem → Nat → Nat × Bool
  | 0, _, k => (k, false)
  | n + 1, s, k => match stepW tbl s with
    | some s' => countW tbl n s' (k + 1)
    | none => (k, true)

end Brownfield.WRP

open Brownfield.WRP in
#eval countSrc 2000000 cfg0 0

open Brownfield.WRP VIRC Brownfield.S2BS Brownfield.S2BX in
#eval countW (lower2T Γwj (eTyWj 1 1 4660 1 0) []).2 20000000 s0 0
