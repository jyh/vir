/-
  row 1080: the non-author read of rows 1077 and 1079 and of RanArgs.lean, the parts that Lean can answer. Written before its build. Nothing imports this file.
  1. `p1c_ran` has two closed calls. Both have `\` NUL `a` NUL in `from` and nothing behind it: the one that ends in FAULT stops because the loop runs out of `from`, a READ. The overflow of the CVE is a WRITE behind `user_args`. Here is the packet's own input for it, V2 of s4/:
     `\` and `x`, then `AAAA`, a buffer of 4 cells, k = 2. The loop's text has 8 cells. PREDICTED: `v2_fault`, from `p1c_ran` with no premise left: FAULT, and the four cells behind the buffer, which hold 0x77 before the call, hold it after.
  2. `p1c_closed_wrong` calls with k = 1 and a buffer of four cells; the caller's size for the one argument `\` is 2, and there the text does not fit. Does a wrong text come back where `size` and k are the caller's? PREDICTED: yes, `own_wrong`: `\` and `a`, one more NUL behind them,
     `size` 4, k = 2: status 0 and NUL, `a`, space, NUL. The hardened fixed loop leaves `\`, space, `a`, NUL on the same machine: `own_right`, from `p2j_ran_args_steps`.
  3. Is the status FAULT exactly where no text fits? PREDICTED: `status_iff`, from the statement of `p1c_ran` alone.
-/
import Brownfield.S2B.RanUc
import Brownfield.S2B.RanUjSteps

namespace Brownfield.R1080
open VIRC VIRL1 VIRL2 Brownfield.S2BE
open Brownfield.S2BRan (Called)
open Brownfield.S2BRanC (PR p1c_ran)
open Brownfield.SP1 (p1Out)

/-- V2's memory of the arguments: `\` NUL `x` NUL `AAAA` NUL. -/
def fromV2 : List Nat := [92, 0, 120, 0, 65, 65, 65, 65, 0]

/-- `cpu0` of RanUp.lean with V2 in `from`, and 0x77 in the four cells behind `user_args`. -/
def cpuV2 : X86.Cpu :=
  { regs := { r14 := 0x200120000000, rbx := 0x200130000000, r12 := 0x2001000FFFE0, rsp := 0x2001100FFFF8 }, rip := 0x200000000000,
    mem := X86.Mem.empty.writeN 0x2001100FFFF8 0x500000 8 |>.writeN 0x200130000010 0x200100000000 8 |>.writeN 0x200130000018 0x200110000000 8
      |>.writeN 0x2001000FFFE0 0x200200001000 8 |>.writeN 0x2001000FFFE8 9 8 |>.writeN 0x2001000FFFF0 0x200300001000 8 |>.writeN 0x2001000FFFF8 4 8
      |>.writeN 0x200200001000 92 8 |>.writeN 0x200200001008 0 8 |>.writeN 0x200200001010 120 8 |>.writeN 0x200200001018 0 8
      |>.writeN 0x200200001020 65 8 |>.writeN 0x200200001028 65 8 |>.writeN 0x200200001030 65 8 |>.writeN 0x200200001038 65 8 |>.writeN 0x200200001040 0 8
      |>.writeN 0x200300001020 0x77 8 |>.writeN 0x200300001028 0x77 8 |>.writeN 0x200300001030 0x77 8 |>.writeN 0x200300001038 0x77 8 }

theorem calledV2 : Called fromV2 4 0x500000 cpuV2 where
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
  arg2 := by decide +kernel
  arg3 := by decide +kernel
  cells := by decide +kernel

/-- What lies behind `user_args` before the call. -/
theorem marks : ∀ i : Fin 4, cpuV2.mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 (4 + i.val))) 8 = 0x77 := by decide +kernel

/-- The control of `marks`: another number is refused. -/
example : True := by
  fail_if_success
    have : ∀ i : Fin 4, cpuV2.mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 (4 + i.val))) 8 = 0x78 := by decide +kernel
  trivial

/-- The text that the vulnerable loop writes on V2: 8 cells, for a buffer of 4. -/
theorem textV2 : p1Out fromV2 (BitVec.ofInt 64 2).toNat = some [0, 120, 32, 65, 65, 65, 65, 32] := by decide

/-- **The overflow of CVE-2021-3156 on the packet's input, stopped:** the machine is back with FAULT and the four cells behind `user_args` hold what they held. -/
theorem v2_fault : ∃ n, (X86.runP (PR S2BRan.S4.ilen 4 2) n cpuV2).rip = 0x500000 ∧ (X86.runP (PR S2BRan.S4.ilen 4 2) n cpuV2).mem.readN 0x200130000000 8 = 1 ∧
    ∀ i : Nat, i < 4 → (X86.runP (PR S2BRan.S4.ilen 4 2) n cpuV2).mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 (4 + i))) 8 = 0x77 := by
  obtain ⟨n, ⟨-, h2, -⟩, hor, -, -, hB⟩ := p1c_ran S2BRan.S4.ilen_ok 4 2 (by decide) (by decide) (by decide) fromV2 (by decide) (by decide) (by decide) 4 (by decide) (by decide) 4 (by decide) (by decide) (by decide) calledV2
  rcases hor with ⟨S, hS, hL, -⟩ | ⟨-, h4⟩
  · obtain rfl : S = [0, 120, 32, 65, 65, 65, 65, 32] := Option.some.inj (hS.symm.trans textV2)
    exact absurd hL (by decide)
  · exact ⟨n, h2, h4, fun i hi => (hB i hi).trans (marks ⟨i, hi⟩)⟩

/-- `\` and `a` as arguments, and one NUL behind them. -/
def cpuW : X86.Cpu :=
  { regs := { r14 := 0x200120000000, rbx := 0x200130000000, r12 := 0x2001000FFFE0, rsp := 0x2001100FFFF8 }, rip := 0x200000000000,
    mem := X86.Mem.empty.writeN 0x2001100FFFF8 0x500000 8 |>.writeN 0x200130000010 0x200100000000 8 |>.writeN 0x200130000018 0x200110000000 8
      |>.writeN 0x2001000FFFE0 0x200200001000 8 |>.writeN 0x2001000FFFE8 5 8 |>.writeN 0x2001000FFFF0 0x200300001000 8 |>.writeN 0x2001000FFFF8 4 8
      |>.writeN 0x200200001000 92 8 |>.writeN 0x200200001008 0 8 |>.writeN 0x200200001010 97 8 |>.writeN 0x200200001018 0 8 |>.writeN 0x200200001020 0 8 }

theorem calledW : Called [92, 0, 97, 0, 0] 4 0x500000 cpuW where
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
  arg2 := by decide +kernel
  arg3 := by decide +kernel
  cells := by decide +kernel

/-- **A wrong text comes back where `size` and k are the caller's:** `\` and `a`, `size` 4, k = 2: a normal return with NUL, `a`, space, NUL. The checks see nothing, for the loop stays inside of both buffers. -/
theorem own_wrong : ∃ n, (X86.runP (PR S2BRan.S4.ilen 4 2) n cpuW).rip = 0x500000 ∧ (X86.runP (PR S2BRan.S4.ilen 4 2) n cpuW).mem.readN 0x200130000000 8 = 0 ∧
    (X86.runP (PR S2BRan.S4.ilen 4 2) n cpuW).mem.readN 0x200120000000 8 = 1 ∧ (X86.runP (PR S2BRan.S4.ilen 4 2) n cpuW).mem.readN 0x200300001000 8 = 0 ∧
    (X86.runP (PR S2BRan.S4.ilen 4 2) n cpuW).mem.readN 0x200300001008 8 = 97 ∧ (X86.runP (PR S2BRan.S4.ilen 4 2) n cpuW).mem.readN 0x200300001010 8 = 32 ∧
    (X86.runP (PR S2BRan.S4.ilen 4 2) n cpuW).mem.readN 0x200300001018 8 = 0 := by
  obtain ⟨n, ⟨-, h2, -⟩, hor, -, -, -⟩ := p1c_ran S2BRan.S4.ilen_ok 4 2 (by decide) (by decide) (by decide) [92, 0, 97, 0, 0] (by decide) (by decide) (by decide) 4 (by decide) (by decide) 1 (by decide) (by decide) (by decide) calledW
  have e : p1Out [92, 0, 97, 0, 0] (BitVec.ofInt 64 2).toNat = some [0, 97, 32, 32] := by decide
  rcases hor with ⟨S, hS, -, h4, h5, -, hc, -⟩ | ⟨hn, -⟩
  · obtain rfl : S = [0, 97, 32, 32] := Option.some.inj (hS.symm.trans e)
    exact ⟨n, h2, h4, h5, hc 0 (by decide), hc 1 (by decide), hc 2 (by decide), hc 3 (by decide)⟩
  · exact (hn ⟨_, e, by decide⟩).elim

/-- The hardened fixed loop on the same machine: `\`, space, `a`, NUL. -/
theorem own_right : ∃ n, n ≤ 118056 ∧ (X86.runP (S2BRanVJ.PR S2BRan.S4.ilen 4 2) n cpuW).rip = 0x500000 ∧ (X86.runP (S2BRanVJ.PR S2BRan.S4.ilen 4 2) n cpuW).mem.readN 0x200120000000 8 = 1 ∧
    (X86.runP (S2BRanVJ.PR S2BRan.S4.ilen 4 2) n cpuW).mem.readN 0x200300001000 8 = 92 ∧ (X86.runP (S2BRanVJ.PR S2BRan.S4.ilen 4 2) n cpuW).mem.readN 0x200300001008 8 = 32 ∧
    (X86.runP (S2BRanVJ.PR S2BRan.S4.ilen 4 2) n cpuW).mem.readN 0x200300001010 8 = 97 ∧ (X86.runP (S2BRanVJ.PR S2BRan.S4.ilen 4 2) n cpuW).mem.readN 0x200300001018 8 = 0 := by
  obtain ⟨n, hn, -, h2, -, -, h5, -, hc, -, -⟩ := S2BArgs.p2j_ran_args_steps S2BRan.S4.ilen_ok [[92], [97]] (by decide) (by decide) [0] (by decide) (by decide) 4 4 (by decide) (by decide) (by decide) (by decide) calledW
  exact ⟨n, Nat.le_trans hn (by decide +kernel), h2, h5, hc 0 (by decide), hc 1 (by decide), hc 2 (by decide), hc 3 (by decide)⟩

/-- **The status is FAULT exactly where the loop has no text that fits,** and it is 0 or 1. -/
theorem status_iff {ilen : X86.Op → Nat} (hlen : ∀ o, 1 ≤ ilen o ∧ ilen o ≤ 15) (size k : Int) (hszR : inRange size = true) (hkR : inRange k = true) (hk : (BitVec.ofInt 64 k).toNat ≠ 0)
    (l : List Nat) (hl : 0 < l.length) (hb : ∀ b ∈ l, b < 256) (hl2 : l.length ≤ 2 ^ 20) (Lu : Nat) (hu : 0 < Lu) (hu2 : Lu ≤ 2 ^ 20)
    {ret0 : W} (hret : X86.canonical ret0 = true) {s : X86.Cpu} (h : Called l Lu ret0 s) :
    ∃ n, (X86.runP (PR ilen size k) n s).rip = ret0 ∧
      ((X86.runP (PR ilen size k) n s).mem.readN 0x200130000000 8 = 1 ↔ ¬ ∃ S, p1Out l (BitVec.ofInt 64 k).toNat = some S ∧ S.length ≤ Lu) ∧
      ((X86.runP (PR ilen size k) n s).mem.readN 0x200130000000 8 = 0 ↔ ∃ S, p1Out l (BitVec.ofInt 64 k).toNat = some S ∧ S.length ≤ Lu) := by
  obtain ⟨n, ⟨-, h2, -⟩, hor, -⟩ := p1c_ran hlen size k hszR hkR hk l hl hb hl2 Lu hu hu2 1 (by decide) (by decide) hret h
  rcases hor with ⟨S, hS, hL, h4, -⟩ | ⟨hn, h4⟩
  · refine ⟨n, h2, ⟨fun h1 => ?_, fun hn => (hn ⟨S, hS, hL⟩).elim⟩, ⟨fun _ => ⟨S, hS, hL⟩, fun _ => h4⟩⟩
    rw [h4] at h1
    exact absurd h1 (by decide)
  · refine ⟨n, h2, ⟨fun _ => hn, fun _ => h4⟩, ⟨fun h0 => ?_, fun he => (hn he).elim⟩⟩
    rw [h4] at h0
    exact absurd h0 (by decide)

end Brownfield.R1080

#print axioms Brownfield.R1080.v2_fault
#print axioms Brownfield.R1080.own_wrong
#print axioms Brownfield.R1080.own_right
#print axioms Brownfield.R1080.status_iff
