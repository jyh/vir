/-
  row 1104, a measurement and no theorem: where the word machine's run on the closed call of Brownfield/S2B/CaresHarm.lean ends, and every access through the buffer on the way, in bounds or not (first written when the kernel's answer was false: bf-1489, bf-1490, bf-1492). Its text up to the run is that file's, put in by a script.
-/
import Brownfield.S2B.RanBehind
import Brownfield.UncheckedRun

namespace Brownfield.S2BRanH
open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB Brownfield.STU Brownfield.BB
open Brownfield.S2BRan (base envLo env0 stkLo rsp0 fr ua regF regF_at layUa)
open Brownfield.S2BRanC (held_union mc call_live)
open Brownfield.S2BRanB
open Brownfield.UR
open Brownfield

/-! ## 1. The code -/

section
variable (ilen : X86.Op → Nat)

def CRu : S3.Ctx3 := S3.ctxOfU ilen (lower2T Γw eTyW []).2 (lower2T Γw eTyW []).1 base
def PRu : X86.Program := S3.lower3u ilen (lower2T Γw eTyW []).2 (lower2T Γw eTyW []).1 base

set_option maxRecDepth 200000 in
theorem size_boundU : Nat.ble (15 * (S3.entryStub (S3.mainAddr (CRu ilen)) ++ S3.exitCode S3.stFault ++ S3.exitCode S3.stOvf ++ S3.exitCode S3.stRes).length
      + gszB (CRu ilen) (lower2T Γw eTyW []).1
      + ((lower2T Γw eTyW []).2.zipIdx.map fun p => gszB (CRu ilen) p.1.2).sum) (2 ^ 40) = true := by
  by_kernel

theorem bytesU_le (h : ∀ o, ilen o ≤ 15) : S3.bytes (CRu ilen) (S3.allCode (CRu ilen) (lower2T Γw eTyW []).2 (lower2T Γw eTyW []).1) ≤ 2 ^ 40 := by
  have hC : ∀ o, (CRu ilen).ilen o ≤ 15 := h
  refine Nat.le_trans (bytes_allCode_le hC _ _) (Nat.le_trans ?_ (Nat.le_of_ble_eq_true (size_boundU ilen)))
  exact Nat.add_le_add_right (Nat.add_le_add_right (bytes_le_len hC _) _) _

theorem hcanonU (h : ∀ o, ilen o ≤ 15) : ∀ a i, (PRu ilen).at? a = some i → X86.canonical a = true := by
  intro a i hi
  have hm : (a, i) ∈ S3.asm (CRu ilen) base (S3.allCode (CRu ilen) (lower2T Γw eTyW []).2 (lower2T Γw eTyW []).1) := X86.at?_mem_at hi
  have hb0 : base.toNat = 0x200000000000 := by decide
  have hb := bytesU_le ilen h
  have := asm_at_le _ _ _ (by omega) hm
  exact canonical_of_lt (by omega)

/-- The entry stub's return point. -/
def stubU : W := base + BitVec.ofNat 64 (S3.bytes (CRu ilen) (S3.stubHead (CRu ilen)))

end

/-! ## 2. The call -/

/-- The cells of `cpuB` around the call: the buffer's two, the name's three, 512 in front and one behind. -/
def σB : Store := stB [92, 46, 0] 2 cpuB ⊎ aroundB 3 2 1 cpuB

theorem wf1 : (stB [92, 46, 0] 2 cpuB).WF := wfN (by decide) (by decide)
theorem wf2 : (aroundB 3 2 1 cpuB).WF := wfA (by decide)
theorem ap12 : Apart (stB [92, 46, 0] 2 cpuB) (aroundB 3 2 1 cpuB) := apB (l := [92, 46, 0])
theorem wfB : σB.WF := wf_union wf1 wf2 ap12
theorem plB : Placed σB := placed_union (plN (by decide) (by decide)) (plA (by decide) (by decide) (by decide))
theorem clB : CellsInR σB := cells_union (clN (by decide)) clA
theorem heldB : S2BXC.Held σB cpuB.mem := held_union wf1 (disj_of_apart wf1 wf2 ap12) wf2 (heldN (by decide) (by decide) (by decide) (by decide) calledB2) (heldA (by decide))

theorem lookName : σB.R.lookup (ua + ((2 : Nat) : Int)) = some 3 := lookupR_left (lookupR_left (region_lookup (regF_at _ _ _)))
theorem lookBuf : σB.R.lookup ua = some 2 :=
  lookupR_left (lookupR_right (wf_region (by decide) (regF_at _ _ _)) (wf_region (by decide) (regF_at _ _ _)) apN (region_lookup (regF_at _ _ _)))

def LB (ilen : X86.Op → Nat) : S3.Lay3 := S2BRan.layU (stubU ilen) 0x500000 (VIRBridge.Live σB scaleLay)

theorem okL (ilen : X86.Op → Nat) : (LB ilen).Ok := S2BRan.layU_ok wfB plB clB fun p n hp => by
  rcases lookupU hp with hp | hp <;> rcases lookupU hp with hp | hp <;> obtain ⟨rfl, -⟩ := region_inv (regF_at _ _ _) hp <;> unfold fr ua <;> omega

/-- The machine's own words. -/
def wB : WMem := fun a => cpuB.mem.readN a 8

/-- The name's address and its length, the buffer's address and its length. -/
def ρB : List W := [0x200300001010, 3, 0x200300001000, 2]

theorem callU (ilen : X86.Op → Nat) : S3.DriverCall (LB ilen) ρB wB cpuB := by
  have d := call_live (callB (l := [92, 46, 0]) (Lu := 2) (by decide) wfB plB clB heldB (stubU ilen) calledB2) (L₂ := VIRBridge.Live σB scaleLay) (w₂ := wB) (fun _ _ => rfl)
  have e : [scaleLay (ua + ((2 : Nat) : Int)), BitVec.ofNat 64 [92, 46, 0].length, scaleLay ua, BitVec.ofNat 64 2] = ρB := by decide
  rw [e] at d
  exact d

/-- The live cells that the run may load from and store to: the buffer's two and the name's three. The cell behind the name is live in the layout and is not in the test. -/
def roomH : Room where
  env := 1048544
  stk := 1048576
  buf := 2048
  live a := a == 0x200300001000 || a == 0x200300001008 || a == 0x200300001010 || a == 0x200300001018 || a == 0x200300001020

theorem live_name {i : Nat} (hi : i < 3) : VIRBridge.Live σB scaleLay (cellAddr 0x200300001010 (BitVec.ofNat 64 i)) :=
  ⟨ua + ((2 : Nat) : Int), 3, i, lookName, hi, by rw [show scaleLay (ua + ((2 : Nat) : Int)) = 0x200300001010 by decide]⟩

theorem live_buf {i : Nat} (hi : i < 2) : VIRBridge.Live σB scaleLay (cellAddr 0x200300001000 (BitVec.ofNat 64 i)) :=
  ⟨ua, 2, i, lookBuf, hi, by rw [layUa]⟩

/-! ## 3. The run -/

/-- What the end of the word machine's run is asked: the answer 3, the buffer 1 and 46, the name 0, 46, 0. -/
def endB : Option (List W × WMem) → Bool
  | some (ws, m) => ws == [3] && m 0x200300001000 == 1 && m 0x200300001008 == 46 && m 0x200300001010 == 0 && m 0x200300001018 == 46 && m 0x200300001020 == 0
  | none => false

/-- Where the run stops, and why: the step, what the tests say, the kind of code, the words at hand. -/
def kind : WCode → String
  | .ret _ => "ret" | .letE _ _ => "letE" | .load off _ _ => s!"load {off}" | .store off _ _ _ => s!"store {off}" | .app _ _ => "app" | .ite _ _ _ => "ite" | .case _ _ _ _ _ => "case" | .mop _ _ _ => "mop"

def res : WRes → String | .ok ws => s!"ok {ws.map (·.toNat)}" | .ovf => "ovf" | .bad => "bad"

/-- An access out of its capability: what, the length, the index. Nothing, if it is in bounds. -/
def out (n : Nat) (ρ : List W) : WCode → List String
  | .load off i _ => match ρ[off]?, ρ[off + 1]?, evalW ρ i with
    | some b, some l, .ok [i] => if 0 ≤ i.toInt ∧ i.toInt < l.toInt then [] else [s!"step {n}: LOAD out of bounds, buffer {b.toNat}, length {l.toNat}, index {i.toNat}, address {(cellAddr b i).toNat}"]
    | _, _, _ => []
  | .store off i v _ => match ρ[off]?, ρ[off + 1]?, evalW ρ i with
    | some b, some l, .ok [i] => if 0 ≤ i.toInt ∧ i.toInt < l.toInt then [] else [s!"step {n}: STORE out of bounds, buffer {b.toNat}, length {l.toNat}, index {i.toNat}, address {(cellAddr b i).toNat}, value {res (evalW ρ v)}"]
    | _, _, _ => []
  | _ => []

/-- The accesses through the buffer that are in bounds, for the count beside them. -/
def inside (n : Nat) (ρ : List W) : WCode → List String
  | .load off i _ => match ρ[off]?, evalW ρ i with
    | some b, .ok [i] => if b.toNat = 0x200300001000 then [s!"step {n}: load, buffer, index {i.toNat}"] else []
    | _, _ => []
  | .store off i v _ => match ρ[off]?, evalW ρ i with
    | some b, .ok [i] => if b.toNat = 0x200300001000 then [s!"step {n}: store, buffer, index {i.toNat}, value {res (evalW ρ v)}"] else []
    | _, _ => []
  | _ => []

def trace (tbl : Table) (R : Room) : Nat → Nat → WSt × WMem → List String
  | 0, n, _ => [s!"no fuel at {n}"]
  | f + 1, n, X => match X with
    | (.done ws, m) => [s!"done at {n}: {ws.map (·.toNat)}; cells {[0x200300001000, 0x200300001008, 0x200300001010, 0x200300001018, 0x200300001020].map fun a : W => (m a).toNat}"]
    | (.run c ρ k, m) => (match out n ρ c with | [] => inside n ρ c | l => l) ++ (if (roomB R c ρ k && codeB R ρ c) = true then (match stepU tbl (.run c ρ k, m) with | some W' => trace tbl R f (n + 1) W' | none => [s!"no step at {n}: {kind c}, env {ρ.map (·.toNat)}, frames {k.length}"])
      else [s!"test at {n}: {kind c}, room {roomB R c ρ k}, code {codeB R ρ c}, env {ρ.map (·.toNat)}, frames {k.length}"])
    | (.fault, _) => [s!"fault at {n}"]
    | (.ovf, _) => [s!"ovf at {n}"]

#eval trace (lower2T Γw eTyW []).2 roomH 4000 0 (.run (lower2T Γw eTyW []).1 ρB [], wB)

end Brownfield.S2BRanH
