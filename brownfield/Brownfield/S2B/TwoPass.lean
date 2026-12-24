/-
  Row 1138 (PREDICTIONS-CARES-TWO-PASS): THE TWO PASSES OF `ares_create_query` IN c-ares 1.11.0 (CVE-2016-5180) ON ONE MACHINE: the compiled count runs, the caller moves the count's answer into the size of the buffer, and the compiled name writer runs in a buffer of that size. ON ITS PREMISES (a table of instruction lengths from 1 to 15; a name without a NUL that is on the bug, `endsEscL`; any bytes behind its NUL; under 2^20 cells together; a number M of cells from 1 to 2^20; a machine at the count's call, `CalledK`; two canonical return addresses), `two_pass` gives NO size to the writer: the size is what the count's run left in the answer cell.
  - Part 1: two closed addresses that do not meet; the address of a cell as a number. Part 2: `glueC`, the caller's moves, a function in Lean of the machine and of two constants of the caller (the name's number of cells, the address to come back to); from the machine after the count's run it gives the writer's machine at its call (`glue_called`).
  - Part 3: `two_pass`. Part 4: one closed call, on a machine whose fourth argument cell holds a pattern before the first pass.
  What it does NOT say: that any instruction performs the caller's moves (`glueC` is no compiled code and no step of the model: between the two runs the model does nothing); that the caller reads anything but the answer cell (the name's address, its number of cells, the buffer's address, the two bounds and the return address are written again as constants: `kv_ran` says nothing of those cells after the count's run); that one image holds both codes and runs them (each run is of its own `Program`; TwoPassCode.lean has the count's code against each writer's, `codes_apart`: for a table of instruction lengths of at most 15, no address has an instruction of the count and of a writer; it says nothing of the two writers against each other, and they stand at one base);
  that the cell behind the buffer held anything else BEFORE THE FIRST PASS ("as they were" is here "as the count's run left them": `kv_ran` says nothing of the buffer's cells); that the library calls its writer so (`ares_create_query` allocates the buffer between its two passes; here the buffer stands at a constant address and nothing is allocated); anything of a name that is not on the bug.
-/
import Brownfield.S2B.RanKv

namespace Brownfield.S2BTwo
open VIRC (W cellAddr cellAddr_toNat)
open Brownfield.CS (enc)
open Brownfield.CR (endsEscL cntL enc_on on_dot cnt_dot)
open Brownfield.S2BRan (Called)
open Brownfield.S2BRanE (encDot)
open Brownfield.S2BRanH (PRu)
open Brownfield.S2BRanK (PKr CalledK kv_ran cpuK)
open Brownfield.S2BRanS (wv_own_size enc_le2)

/-! ## 1. Addresses -/

/-- Two words at least 8 bytes apart do not meet. (X86WitCrReaches.lean's `apart_of`, which this file's imports do not hold; copied by script.) -/
theorem apart_of {a a' : W} (h : a.toNat + 8 ≤ a'.toNat ∧ a'.toNat + 8 ≤ 2 ^ 64 ∨ a'.toNat + 8 ≤ a.toNat ∧ a.toNat + 8 ≤ 2 ^ 64) :
    VIRBridge.Apart a a' := by
  intro i j hi hj e
  have e' := congrArg BitVec.toNat e
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at e'
  omega

/-- The address of a cell of the name, as a number. -/
theorem name_cell {i : Nat} (hi : i < 2 ^ 20) : (cellAddr 0x200200001000 (BitVec.ofNat 64 i)).toNat = 0x200200001000 + 8 * i := by
  have h0 : (0x200200001000 : W).toNat = 0x200200001000 := by decide
  have h := cellAddr_toNat (0x200200001000 : W) i (by omega)
  omega

/-- The address of a cell of the buffer or behind it, as a number. -/
theorem buf_cell {i : Nat} (hi : i < 2 ^ 32) : (cellAddr 0x200300001000 (BitVec.ofNat 64 i)).toNat = 0x200300001000 + 8 * i := by
  have h0 : (0x200300001000 : W).toNat = 0x200300001000 := by decide
  have h := cellAddr_toNat (0x200300001000 : W) i (by omega)
  omega

/-! ## 2. The caller's moves between the two passes -/

-- BEGIN tools/mk_two_pass_mem.py (generated; do not edit between the markers)
/-- The memory after the seven words that the caller writes between the two passes, the last write outermost: the return address (0x2001100FFFF8); the lower bound of the environment (0x200130000010); the lower bound of the stack (0x200130000018); the first argument: the name's address (0x2001000FFFE0); the second argument: the name's number of cells (0x2001000FFFE8); the third argument: the buffer's address (0x2001000FFFF0); the fourth argument, the size of the buffer: WHAT THE ANSWER CELL HOLDS (0x2001000FFFF8). -/
def glueMem (len : Nat) (ret1 : W) (m : X86.Mem) : X86.Mem :=
  ((((((m.writeN 0x2001100FFFF8 ret1 8).writeN 0x200130000010 0x200100000000 8).writeN 0x200130000018 0x200110000000 8).writeN 0x2001000FFFE0 0x200200001000 8).writeN 0x2001000FFFE8 (BitVec.ofNat 64 len) 8).writeN 0x2001000FFFF0 0x200300001000 8).writeN 0x2001000FFFF8 (m.readN 0x200120000000 8) 8

/-- After the seven writes, the return address is read back. -/
theorem glueMem_ret (len : Nat) (ret1 : W) (m : X86.Mem) : (glueMem len ret1 m).readN 0x2001100FFFF8 8 = ret1 := by
  unfold glueMem
  rw [VIRBridge.readN_writeN_apart _ _ _ _ (apart_of (a := 0x2001000FFFF8) (a' := 0x2001100FFFF8) (by decide +kernel)),
    VIRBridge.readN_writeN_apart _ _ _ _ (apart_of (a := 0x2001000FFFF0) (a' := 0x2001100FFFF8) (by decide +kernel)),
    VIRBridge.readN_writeN_apart _ _ _ _ (apart_of (a := 0x2001000FFFE8) (a' := 0x2001100FFFF8) (by decide +kernel)),
    VIRBridge.readN_writeN_apart _ _ _ _ (apart_of (a := 0x2001000FFFE0) (a' := 0x2001100FFFF8) (by decide +kernel)),
    VIRBridge.readN_writeN_apart _ _ _ _ (apart_of (a := 0x200130000018) (a' := 0x2001100FFFF8) (by decide +kernel)),
    VIRBridge.readN_writeN_apart _ _ _ _ (apart_of (a := 0x200130000010) (a' := 0x2001100FFFF8) (by decide +kernel))]
  exact VIRBridge.readN_writeN _ _ _

/-- After the seven writes, the lower bound of the environment is read back. -/
theorem glueMem_envLow (len : Nat) (ret1 : W) (m : X86.Mem) : (glueMem len ret1 m).readN 0x200130000010 8 = 0x200100000000 := by
  unfold glueMem
  rw [VIRBridge.readN_writeN_apart _ _ _ _ (apart_of (a := 0x2001000FFFF8) (a' := 0x200130000010) (by decide +kernel)),
    VIRBridge.readN_writeN_apart _ _ _ _ (apart_of (a := 0x2001000FFFF0) (a' := 0x200130000010) (by decide +kernel)),
    VIRBridge.readN_writeN_apart _ _ _ _ (apart_of (a := 0x2001000FFFE8) (a' := 0x200130000010) (by decide +kernel)),
    VIRBridge.readN_writeN_apart _ _ _ _ (apart_of (a := 0x2001000FFFE0) (a' := 0x200130000010) (by decide +kernel)),
    VIRBridge.readN_writeN_apart _ _ _ _ (apart_of (a := 0x200130000018) (a' := 0x200130000010) (by decide +kernel))]
  exact VIRBridge.readN_writeN _ _ _

/-- After the seven writes, the lower bound of the stack is read back. -/
theorem glueMem_stkLow (len : Nat) (ret1 : W) (m : X86.Mem) : (glueMem len ret1 m).readN 0x200130000018 8 = 0x200110000000 := by
  unfold glueMem
  rw [VIRBridge.readN_writeN_apart _ _ _ _ (apart_of (a := 0x2001000FFFF8) (a' := 0x200130000018) (by decide +kernel)),
    VIRBridge.readN_writeN_apart _ _ _ _ (apart_of (a := 0x2001000FFFF0) (a' := 0x200130000018) (by decide +kernel)),
    VIRBridge.readN_writeN_apart _ _ _ _ (apart_of (a := 0x2001000FFFE8) (a' := 0x200130000018) (by decide +kernel)),
    VIRBridge.readN_writeN_apart _ _ _ _ (apart_of (a := 0x2001000FFFE0) (a' := 0x200130000018) (by decide +kernel))]
  exact VIRBridge.readN_writeN _ _ _

/-- After the seven writes, the first argument is read back. -/
theorem glueMem_arg0 (len : Nat) (ret1 : W) (m : X86.Mem) : (glueMem len ret1 m).readN 0x2001000FFFE0 8 = 0x200200001000 := by
  unfold glueMem
  rw [VIRBridge.readN_writeN_apart _ _ _ _ (apart_of (a := 0x2001000FFFF8) (a' := 0x2001000FFFE0) (by decide +kernel)),
    VIRBridge.readN_writeN_apart _ _ _ _ (apart_of (a := 0x2001000FFFF0) (a' := 0x2001000FFFE0) (by decide +kernel)),
    VIRBridge.readN_writeN_apart _ _ _ _ (apart_of (a := 0x2001000FFFE8) (a' := 0x2001000FFFE0) (by decide +kernel))]
  exact VIRBridge.readN_writeN _ _ _

/-- After the seven writes, the second argument is read back. -/
theorem glueMem_arg1 (len : Nat) (ret1 : W) (m : X86.Mem) : (glueMem len ret1 m).readN 0x2001000FFFE8 8 = BitVec.ofNat 64 len := by
  unfold glueMem
  rw [VIRBridge.readN_writeN_apart _ _ _ _ (apart_of (a := 0x2001000FFFF8) (a' := 0x2001000FFFE8) (by decide +kernel)),
    VIRBridge.readN_writeN_apart _ _ _ _ (apart_of (a := 0x2001000FFFF0) (a' := 0x2001000FFFE8) (by decide +kernel))]
  exact VIRBridge.readN_writeN _ _ _

/-- After the seven writes, the third argument is read back. -/
theorem glueMem_arg2 (len : Nat) (ret1 : W) (m : X86.Mem) : (glueMem len ret1 m).readN 0x2001000FFFF0 8 = 0x200300001000 := by
  unfold glueMem
  rw [VIRBridge.readN_writeN_apart _ _ _ _ (apart_of (a := 0x2001000FFFF8) (a' := 0x2001000FFFF0) (by decide +kernel))]
  exact VIRBridge.readN_writeN _ _ _

/-- After the seven writes, the fourth argument is read back. -/
theorem glueMem_arg3 (len : Nat) (ret1 : W) (m : X86.Mem) : (glueMem len ret1 m).readN 0x2001000FFFF8 8 = m.readN 0x200120000000 8 := by
  unfold glueMem
  exact VIRBridge.readN_writeN _ _ _

/-- **The seven writes leave every word at or above 0x200130000020** (the end of the highest of the seven words). -/
theorem glueMem_over (len : Nat) (ret1 : W) (m : X86.Mem) {a : W} (h1 : 0x200130000020 ≤ a.toNat) (h2 : a.toNat + 8 ≤ 2 ^ 64) :
    (glueMem len ret1 m).readN a 8 = m.readN a 8 := by
  have e0 : (0x2001100FFFF8 : W).toNat = 0x2001100FFFF8 := by decide
  have e1 : (0x200130000010 : W).toNat = 0x200130000010 := by decide
  have e2 : (0x200130000018 : W).toNat = 0x200130000018 := by decide
  have e3 : (0x2001000FFFE0 : W).toNat = 0x2001000FFFE0 := by decide
  have e4 : (0x2001000FFFE8 : W).toNat = 0x2001000FFFE8 := by decide
  have e5 : (0x2001000FFFF0 : W).toNat = 0x2001000FFFF0 := by decide
  have e6 : (0x2001000FFFF8 : W).toNat = 0x2001000FFFF8 := by decide
  unfold glueMem
  rw [VIRBridge.readN_writeN_apart _ _ _ _ (apart_of (a := 0x2001000FFFF8) (a' := a) (Or.inl ⟨by omega, h2⟩)),
    VIRBridge.readN_writeN_apart _ _ _ _ (apart_of (a := 0x2001000FFFF0) (a' := a) (Or.inl ⟨by omega, h2⟩)),
    VIRBridge.readN_writeN_apart _ _ _ _ (apart_of (a := 0x2001000FFFE8) (a' := a) (Or.inl ⟨by omega, h2⟩)),
    VIRBridge.readN_writeN_apart _ _ _ _ (apart_of (a := 0x2001000FFFE0) (a' := a) (Or.inl ⟨by omega, h2⟩)),
    VIRBridge.readN_writeN_apart _ _ _ _ (apart_of (a := 0x200130000018) (a' := a) (Or.inl ⟨by omega, h2⟩)),
    VIRBridge.readN_writeN_apart _ _ _ _ (apart_of (a := 0x200130000010) (a' := a) (Or.inl ⟨by omega, h2⟩)),
    VIRBridge.readN_writeN_apart _ _ _ _ (apart_of (a := 0x2001100FFFF8) (a' := a) (Or.inl ⟨by omega, h2⟩))]
-- END tools/mk_two_pass_mem.py

/-- **`glueC`: THE CALLER'S MOVES BETWEEN THE TWO PASSES.** `rip` at the writer's code; the four registers of a call (the count's run leaves the stack pointer one word up, and nothing is known of the other three); the seven words of `glueMem`. `len` (the name's number of cells) and `ret1` (where the writer comes back to) are the caller's constants. THE SIZE IS NOT GIVEN: the fourth argument cell gets what the answer cell holds. -/
def glueC (len : Nat) (ret1 : W) (s : X86.Cpu) : X86.Cpu :=
  { s with rip := 0x200000000000, regs := (((s.regs.set .r14 0x200120000000).set .rbx 0x200130000000).set .r12 0x2001000FFFE0).set .rsp 0x2001100FFFF8, mem := glueMem len ret1 s.mem }

/-- The caller's moves leave every word at or above 0x200130000020. -/
theorem glueC_over (len : Nat) (ret1 : W) (s : X86.Cpu) {a : W} (h1 : 0x200130000020 ≤ a.toNat) (h2 : a.toNat + 8 ≤ 2 ^ 64) :
    (glueC len ret1 s).mem.readN a 8 = s.mem.readN a 8 := glueMem_over len ret1 s.mem h1 h2

/-- **From a machine that is not stopped, has Lu in the answer cell and l in the name's cells, the caller's moves give the writer's machine at its call, with a buffer of Lu cells.** Nothing else is asked of the machine: not its registers, not its `rip`, not the other cells. -/
theorem glue_called {l : List Nat} (hl2 : l.length ≤ 2 ^ 20) {Lu : Nat} (ret1 : W) {s : X86.Cpu} (hs : s.stopped = false)
    (hans : s.mem.readN 0x200120000000 8 = BitVec.ofNat 64 Lu)
    (hcells : ∀ i : Nat, i < l.length → s.mem.readN (cellAddr 0x200200001000 (BitVec.ofNat 64 i)) 8 = BitVec.ofNat 64 (l.getD i 0)) :
    Called l Lu ret1 (glueC l.length ret1 s) where
  stopped := hs
  rip := rfl
  r14 := rfl
  rbx := rfl
  r12 := rfl
  rsp := rfl
  ret := glueMem_ret l.length ret1 s.mem
  envLow := glueMem_envLow l.length ret1 s.mem
  stkLow := glueMem_stkLow l.length ret1 s.mem
  arg0 := glueMem_arg0 l.length ret1 s.mem
  arg1 := glueMem_arg1 l.length ret1 s.mem
  arg2 := glueMem_arg2 l.length ret1 s.mem
  arg3 := Eq.trans (glueMem_arg3 l.length ret1 s.mem) hans
  cells := fun i hi => Eq.trans (glueC_over l.length ret1 s (by have := name_cell (i := i) (by omega); omega) (by have := name_cell (i := i) (by omega); omega)) (hcells i hi)

/-! ## 3. The two passes -/

/-- The machine at the writer's call: the count's run of n steps from s, then the caller's moves. -/
def atW (ilen : X86.Op → Nat) (len : Nat) (ret1 : W) (n : Nat) (s : X86.Cpu) : X86.Cpu := glueC len ret1 (X86.runP (PKr ilen) n s)

/-- **`two_pass`: THE COUNT OF c-ares 1.11.0, THEN THE CALLER'S MOVES, THEN ITS NAME WRITER, ON ONE MACHINE, FOR EVERY NAME ON THE BUG OF CVE-2016-5180.** nm is any list of bytes without a NUL that is `endsEscL` (the writer accepts it, and it ends on an escaped '.'), r any bytes behind its NUL, under 2^20 cells together; `ilen` is any table of lengths from 1 to 15; s is a machine at the count's call (`CalledK`: nothing is asked of its third and fourth argument cells); ret0 and ret1 are canonical addresses.
Then for some n1 the compiled count is back at ret0, not stopped, with `cntL nm` in the answer cell. `atW … n1 s` is that machine after the caller's moves, which read the size of the buffer from the answer cell. From it the writer compiled WITHOUT checks comes back at ret1 with the status of a normal return and the answer `cntL nm + 1`: the bytes of the specification fill the buffer, the ONE cell behind it holds a 0, and the M cells behind that one are as the count's run left them. Compiled WITH checks it comes back with the status FAULT, and the cell behind the buffer is as the count's run left it. -/
theorem two_pass {ilen : X86.Op → Nat} (hlen : ∀ o, 1 ≤ ilen o ∧ ilen o ≤ 15) (nm r : List Nat) (h0 : ∀ b ∈ nm, b ≠ 0 ∧ b < 256) (hr : ∀ b ∈ r, b < 256)
    (hl2 : (nm ++ 0 :: r).length < 2 ^ 20) (hon : endsEscL nm) (M : Nat) (hM : 0 < M) (hM2 : M ≤ 2 ^ 20)
    {ret0 ret1 : W} (hret0 : X86.canonical ret0 = true) (hret1 : X86.canonical ret1 = true) {s : X86.Cpu} (h : CalledK (nm ++ 0 :: r) ret0 s) :
    ∃ n1, ((X86.runP (PKr ilen) n1 s).stopped = false ∧ (X86.runP (PKr ilen) n1 s).rip = ret0) ∧
      (X86.runP (PKr ilen) n1 s).mem.readN 0x200120000000 8 = BitVec.ofNat 64 (cntL nm) ∧
      (∃ n2, ((X86.runP (PRu ilen) n2 (atW ilen (nm ++ 0 :: r).length ret1 n1 s)).stopped = false ∧ (X86.runP (PRu ilen) n2 (atW ilen (nm ++ 0 :: r).length ret1 n1 s)).rip = ret1 ∧
          (X86.runP (PRu ilen) n2 (atW ilen (nm ++ 0 :: r).length ret1 n1 s)).regs.get .rsp = 0x200110100000) ∧
        (X86.runP (PRu ilen) n2 (atW ilen (nm ++ 0 :: r).length ret1 n1 s)).mem.readN 0x200130000000 8 = 0 ∧
        (X86.runP (PRu ilen) n2 (atW ilen (nm ++ 0 :: r).length ret1 n1 s)).mem.readN 0x200120000000 8 = BitVec.ofNat 64 (cntL nm + 1) ∧
        (∀ i : Nat, i < cntL nm → (X86.runP (PRu ilen) n2 (atW ilen (nm ++ 0 :: r).length ret1 n1 s)).mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 i)) 8 = BitVec.ofNat 64 ((enc nm).1.getD i 0)) ∧
        (X86.runP (PRu ilen) n2 (atW ilen (nm ++ 0 :: r).length ret1 n1 s)).mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 (cntL nm))) 8 = 0 ∧
        ∀ i : Nat, cntL nm < i → i ≤ cntL nm + M →
          (X86.runP (PRu ilen) n2 (atW ilen (nm ++ 0 :: r).length ret1 n1 s)).mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 i)) 8 = (X86.runP (PKr ilen) n1 s).mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 i)) 8) ∧
      ∃ n2, ((X86.runP (S2BRanE.PR ilen) n2 (atW ilen (nm ++ 0 :: r).length ret1 n1 s)).stopped = false ∧ (X86.runP (S2BRanE.PR ilen) n2 (atW ilen (nm ++ 0 :: r).length ret1 n1 s)).rip = ret1 ∧
          (X86.runP (S2BRanE.PR ilen) n2 (atW ilen (nm ++ 0 :: r).length ret1 n1 s)).regs.get .rsp = 0x200110100000) ∧
        (X86.runP (S2BRanE.PR ilen) n2 (atW ilen (nm ++ 0 :: r).length ret1 n1 s)).mem.readN 0x200130000000 8 = 1 ∧
        (X86.runP (S2BRanE.PR ilen) n2 (atW ilen (nm ++ 0 :: r).length ret1 n1 s)).mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 (cntL nm))) 8 = (X86.runP (PKr ilen) n1 s).mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 (cntL nm))) 8 := by
  obtain ⟨e1, -, -⟩ := enc_on nm hon
  have hN := enc_le2 nm
  have hll : (nm ++ 0 :: r).length = nm.length + (r.length + 1) := by rw [List.length_append, List.length_cons]
  have hK : cntL nm < 2 ^ 31 := by omega
  obtain ⟨n1, a1, a2, -, -, a5, a6⟩ := kv_ran hlen nm r h0 hr (Nat.le_of_lt hl2) hK hret0 h
  have hC : Called (nm ++ 0 :: r) (cntL nm) ret1 (atW ilen (nm ++ 0 :: r).length ret1 n1 s) := glue_called (Nat.le_of_lt hl2) ret1 a1 a5 a6
  obtain ⟨⟨n2, b1, b2, b3, b4, b5, b6⟩, n3, c1, c2, c3⟩ := wv_own_size hlen nm r h0 hr hl2 hon M hM hM2 hret1 hC
  exact ⟨n1, ⟨a1, a2⟩, a5,
    ⟨n2, b1, b2, b3, b4, b5, fun i h1 h2 => Eq.trans (b6 i h1 h2) (glueC_over (nm ++ 0 :: r).length ret1 (X86.runP (PKr ilen) n1 s) (by have := buf_cell (i := i) (by omega); omega) (by have := buf_cell (i := i) (by omega); omega))⟩,
    n3, c1, c2, Eq.trans c3 (glueC_over (nm ++ 0 :: r).length ret1 (X86.runP (PKr ilen) n1 s) (by have := buf_cell (i := cntL nm) (by omega); omega) (by have := buf_cell (i := cntL nm) (by omega); omega))⟩

/-! ## 4. One closed call -/

/-- RanKv.lean's machine `cpuK` (the name `\.` in three cells, a pattern in the status cell, `rip` at the count's code), with a PATTERN in the fourth argument cell, where `cpuK` holds a 2: so the size that the writer gets is not one that this file's author wrote there. -/
def cpu2 : X86.Cpu := { cpuK with mem := cpuK.mem.writeN 0x2001000FFFF8 0xA5A5A5A5A5A5A5A5 8 }

theorem called2 : CalledK ([92, 46] ++ 0 :: []) 0x500000 cpu2 where
  stopped := by decide
  rip := rfl
  r14 := rfl
  rbx := rfl
  r12 := rfl
  rsp := rfl
  ret := by decide +kernel
  envLow := by decide +kernel
  stkLow := by decide +kernel
  arg0 := by decide +kernel
  arg1 := by decide +kernel
  cells := by decide +kernel

/-- **The two passes on `\.`, on the one machine `cpu2`.** Before the first pass the fourth argument cell holds a pattern and the answer cell 0. The count comes back at 0x500000 with 2 in the answer cell; after the caller's moves the fourth argument cell holds 2. The writer without checks comes back at 0x500008 with a normal return and the answer 3: the buffer holds 1 and 46, and the ONE cell behind it a 0. The writer with checks comes back with the status FAULT. -/
theorem two_pass_closed : (cpu2.mem.readN 0x2001000FFFF8 8 = 0xA5A5A5A5A5A5A5A5 ∧ cpu2.mem.readN 0x200120000000 8 = 0) ∧
    ∃ n1, ((X86.runP (PKr S2BRan.S4.ilen) n1 cpu2).stopped = false ∧ (X86.runP (PKr S2BRan.S4.ilen) n1 cpu2).rip = 0x500000) ∧
      (X86.runP (PKr S2BRan.S4.ilen) n1 cpu2).mem.readN 0x200120000000 8 = 2 ∧
      (atW S2BRan.S4.ilen 3 0x500008 n1 cpu2).mem.readN 0x2001000FFFF8 8 = 2 ∧
      (∃ n2, ((X86.runP (PRu S2BRan.S4.ilen) n2 (atW S2BRan.S4.ilen 3 0x500008 n1 cpu2)).stopped = false ∧ (X86.runP (PRu S2BRan.S4.ilen) n2 (atW S2BRan.S4.ilen 3 0x500008 n1 cpu2)).rip = 0x500008) ∧
        (X86.runP (PRu S2BRan.S4.ilen) n2 (atW S2BRan.S4.ilen 3 0x500008 n1 cpu2)).mem.readN 0x200130000000 8 = 0 ∧
        (X86.runP (PRu S2BRan.S4.ilen) n2 (atW S2BRan.S4.ilen 3 0x500008 n1 cpu2)).mem.readN 0x200120000000 8 = 3 ∧
        (X86.runP (PRu S2BRan.S4.ilen) n2 (atW S2BRan.S4.ilen 3 0x500008 n1 cpu2)).mem.readN 0x200300001000 8 = 1 ∧
        (X86.runP (PRu S2BRan.S4.ilen) n2 (atW S2BRan.S4.ilen 3 0x500008 n1 cpu2)).mem.readN 0x200300001008 8 = 46 ∧
        (X86.runP (PRu S2BRan.S4.ilen) n2 (atW S2BRan.S4.ilen 3 0x500008 n1 cpu2)).mem.readN 0x200300001010 8 = 0) ∧
      ∃ n2, ((X86.runP (S2BRanE.PR S2BRan.S4.ilen) n2 (atW S2BRan.S4.ilen 3 0x500008 n1 cpu2)).stopped = false ∧ (X86.runP (S2BRanE.PR S2BRan.S4.ilen) n2 (atW S2BRan.S4.ilen 3 0x500008 n1 cpu2)).rip = 0x500008) ∧
        (X86.runP (S2BRanE.PR S2BRan.S4.ilen) n2 (atW S2BRan.S4.ilen 3 0x500008 n1 cpu2)).mem.readN 0x200130000000 8 = 1 := by
  obtain ⟨n1, a1, a2, ⟨n2, b1, b2, b3, b4, b5, -⟩, n3, c1, c2, -⟩ :=
    two_pass S2BRan.S4.ilen_ok [92, 46] [] (by decide) (by decide) (by decide) on_dot 1 (by decide) (by decide) (ret0 := 0x500000) (ret1 := 0x500008) (by decide) (by decide) called2
  rw [cnt_dot] at a2 b3 b4 b5
  rw [encDot] at b4
  exact ⟨⟨by decide +kernel, by decide +kernel⟩, n1, a1, a2, Eq.trans (glueMem_arg3 3 0x500008 (X86.runP (PKr S2BRan.S4.ilen) n1 cpu2).mem) a2,
    ⟨n2, ⟨b1.1, b1.2.1⟩, b2, b3, b4 0 (by decide), b4 1 (by decide), b5⟩, n3, ⟨c1.1, c1.2.1⟩, c2⟩

end Brownfield.S2BTwo

#print axioms Brownfield.S2BTwo.glue_called
#print axioms Brownfield.S2BTwo.two_pass
#print axioms Brownfield.S2BTwo.called2
#print axioms Brownfield.S2BTwo.two_pass_closed
