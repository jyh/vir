/-
  STATUS-vir row 729, a PRICE INPUT (no theorem): measure the three word runs `cares_versions_x86_closedV`'s other conjuncts name,
  before the pin: for each, the stop index K (first j with no step, searched to 2000), the end state, and the largest ENV word and
  frame counts on the way. The size function's run is row 728's (K = 33). Audit mode; imports only, edits nothing.
-/
import Brownfield.S2B.X86WitEv
import Brownfield.S2B.WRunDet

namespace Brownfield.S2BX.MEP
open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB Brownfield.WRD Brownfield.S2BX
open Brownfield.CK (cntK)

def sK : WSt × WMem := (.run (lower2T Γk eTyK []).1 [scaleLay p0Z, BitVec.ofNat 64 2] [], scaleMem (σZ ⊎ Store.empty))
def sW : WSt × WMem := (.run (lower2T Γw eTyW []).1
  [scaleLay p0Z, BitVec.ofNat 64 2, scaleLay q1W, BitVec.ofNat 64 (cntK p0Z fnZ 1)] [], scaleMem (σW ⊎ Store.empty))
def sE : WSt × WMem := (.run (lower2T Γe eTyE []).1
  [scaleLay p0Z, BitVec.ofNat 64 2, scaleLay q1W, BitVec.ofNat 64 (1 + 2 : Int).toNat] [], scaleMem (σW ⊎ Store.empty))

def endTag : WSt → String
  | .done ws => s!"done {ws.map (·.toNat)}"
  | .fault => "fault"
  | .ovf => "ovf"
  | .run .. => "run"

def envFr : WSt → Nat × Nat
  | .run c ρ k => (ρ.length + S3.kSize k + S3.grow c, k.length + 1)
  | _ => (0, 0)

/-- One pass: the stop index (none if still running at n), the end tag, and the running maxima. -/
def walk (tbl : Table) : Nat → Nat → WSt × WMem → Nat × Nat → Option Nat × String × Nat × Nat
  | 0, _, s, m => (none, endTag s.1, m)
  | n + 1, j, s, m =>
    let e := envFr s.1
    let m' := (max m.1 e.1, max m.2 e.2)
    match stepW tbl s with
    | some s' => walk tbl n (j + 1) s' m'
    | none => (some j, endTag s.1, m')

end Brownfield.S2BX.MEP

open Brownfield.S2BX.MEP Brownfield.S2BS VIRC in
#eval (walk (lower2T Γk eTyK []).2 2000 0 sK (0, 0), walk (lower2T Γw eTyW []).2 2000 0 sW (0, 0),
  walk (lower2T Γe eTyE []).2 2000 0 sE (0, 0))
