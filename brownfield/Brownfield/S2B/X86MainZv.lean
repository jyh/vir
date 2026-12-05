/-
  STATUS-vir row 728 (PREDICTIONS-CARES-SIZE-X86-MAIN, object M2): X86WitZv's closed witness on the MAIN side. At the name "a"
  the word run of cares_size_fixed's table stops, and no state it reaches has a reason to return RES at `layZ`
  (`Brownfield.WRD.noRes_of_runWS`, the run evaluated), so the right disjunct of `cares_size_x86_closedZ` is refuted and the
  compiled size function's machine run is R3-related to a word run that ends `done` with z + 2 = 3. X86WitZv.lean is not edited.
  FIRST BUILD: the measurement only (K, the end state, the largest ENV and frame counts on the way).
-/
import Brownfield.S2B.X86WitZv
import Brownfield.S2B.WRunDet

namespace Brownfield.S2BX
open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB Brownfield.WRD

/-- cares_size_fixed's code table at its typed instance. -/
def tblZ : Table := (lower2T Γz eTyZ []).2

/-- The word run's start: G's right disjunct names this state. -/
def s0Z : WSt × WMem := (.run (lower2T Γz eTyZ []).1 [scaleLay p0Z, BitVec.ofNat 64 2] [], scaleMem (σZ ⊎ Store.empty))

def stopsAt (j : Nat) : Bool := (stepW tblZ (runWS tblZ j s0Z)).isNone

def endTag : WSt → String
  | .done ws => s!"done {ws.map (·.toNat)}"
  | .fault => "fault"
  | .ovf => "ovf"
  | .run .. => "run"

def envFr : WSt → Nat × Nat
  | .run c ρ k => (ρ.length + S3.kSize k + S3.grow c, k.length + 1)
  | _ => (0, 0)

end Brownfield.S2BX

open Brownfield.S2BX Brownfield.WRD in
#eval ((List.range 401).find? stopsAt, endTag (runWS tblZ 400 s0Z).1,
  ((List.range 401).map (fun j => envFr (runWS tblZ j s0Z).1)).foldl (fun a b => (max a.1 b.1, max a.2 b.2)) (0, 0))
