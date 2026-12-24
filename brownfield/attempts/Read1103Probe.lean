/-
  row 1103, a reader's probe of row 1102 (Brownfield/S2B/RanBehind.lean): two closed calls of the end that `wvc_closed_behind` does not show, the one where the bytes fit. The name lies right behind the buffer in both.
  - `behind_done`: `\.` behind three cells. A normal return, the answer 3, the buffer 1, 46, 0, the name 92, 46, 0 as before.
  - `behind_refused`: `a..` behind two cells. The specification refuses the name, after two bytes: a normal return, the answer 4294967295, the buffer 1, 97, the name as before.
  The cells around hold run_cares.c's pattern. Predicted: `saltbuild EXIT=0`, on propext, Classical.choice and Quot.sound at most.
-/
import Brownfield.S2B.RanBehind

namespace Brownfield.R1103
open VIRC VIRL1 VIRL2
open Brownfield.CS (enc)
open Brownfield.S2BRanE (PR encDot)
open Brownfield.S2BRanB

def cpuF : X86.Cpu :=
  { regs := { r14 := 0x200120000000, rbx := 0x200130000000, r12 := 0x2001000FFFE0, rsp := 0x2001100FFFF8 }, rip := 0x200000000000,
    mem := X86.Mem.empty.writeN 0x2001100FFFF8 0x500000 8 |>.writeN 0x200130000010 0x200100000000 8 |>.writeN 0x200130000018 0x200110000000 8
      |>.writeN 0x2001000FFFE0 0x200300001018 8 |>.writeN 0x2001000FFFE8 3 8 |>.writeN 0x2001000FFFF0 0x200300001000 8 |>.writeN 0x2001000FFFF8 3 8
      |>.writeN 0x200300001000 0xA5A5A5A5A5A5A5A5 8 |>.writeN 0x200300001008 0xA5A5A5A5A5A5A5A5 8 |>.writeN 0x200300001010 0xA5A5A5A5A5A5A5A5 8
      |>.writeN 0x200300001018 92 8 |>.writeN 0x200300001020 46 8 |>.writeN 0x200300001028 0 8 |>.writeN 0x200300001030 0xA5A5A5A5A5A5A5A5 8 }

theorem calledF : CalledB ([92, 46] ++ 0 :: []) 3 0x500000 cpuF where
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

/-- `\.` behind three cells: the three bytes fit, and the name is as it was. -/
theorem behind_done : ∃ n, (X86.runP (PR S2BRan.S4.ilen) n cpuF).rip = 0x500000 ∧ (X86.runP (PR S2BRan.S4.ilen) n cpuF).mem.readN 0x200130000000 8 = 0 ∧
    (X86.runP (PR S2BRan.S4.ilen) n cpuF).mem.readN 0x200120000000 8 = 3 ∧
    (X86.runP (PR S2BRan.S4.ilen) n cpuF).mem.readN 0x200300001000 8 = 1 ∧ (X86.runP (PR S2BRan.S4.ilen) n cpuF).mem.readN 0x200300001008 8 = 46 ∧
    (X86.runP (PR S2BRan.S4.ilen) n cpuF).mem.readN 0x200300001010 8 = 0 ∧
    (X86.runP (PR S2BRan.S4.ilen) n cpuF).mem.readN 0x200300001018 8 = 92 ∧ (X86.runP (PR S2BRan.S4.ilen) n cpuF).mem.readN 0x200300001020 8 = 46 ∧
    (X86.runP (PR S2BRan.S4.ilen) n cpuF).mem.readN 0x200300001028 8 = 0 := by
  obtain ⟨n, ⟨-, h2, -⟩, hor, hN, -, -⟩ := wvc_ran_behind S2BRan.S4.ilen_ok [92, 46] [] (by decide) (by decide) (by decide) 3 (by decide) (by decide) 1 (by decide) (by decide) (by decide) calledF
  rw [encDot] at hor
  rcases hor with ⟨-, h4, h5, hc, -⟩ | ⟨hn, -⟩
  · exact ⟨n, h2, h4, h5, hc 0 (by decide), hc 1 (by decide), hc 2 (by decide), hN 0 (by decide), hN 1 (by decide), hN 2 (by decide)⟩
  · exact absurd hn (by decide)

def cpuG : X86.Cpu :=
  { regs := { r14 := 0x200120000000, rbx := 0x200130000000, r12 := 0x2001000FFFE0, rsp := 0x2001100FFFF8 }, rip := 0x200000000000,
    mem := X86.Mem.empty.writeN 0x2001100FFFF8 0x500000 8 |>.writeN 0x200130000010 0x200100000000 8 |>.writeN 0x200130000018 0x200110000000 8
      |>.writeN 0x2001000FFFE0 0x200300001010 8 |>.writeN 0x2001000FFFE8 4 8 |>.writeN 0x2001000FFFF0 0x200300001000 8 |>.writeN 0x2001000FFFF8 2 8
      |>.writeN 0x200300001000 0xA5A5A5A5A5A5A5A5 8 |>.writeN 0x200300001008 0xA5A5A5A5A5A5A5A5 8
      |>.writeN 0x200300001010 97 8 |>.writeN 0x200300001018 46 8 |>.writeN 0x200300001020 46 8 |>.writeN 0x200300001028 0 8 |>.writeN 0x200300001030 0xA5A5A5A5A5A5A5A5 8 }

theorem calledG : CalledB ([97, 46, 46] ++ 0 :: []) 2 0x500000 cpuG where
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

/-- The specification refuses `a..`, with two bytes written. -/
theorem encRefused : enc [97, 46, 46] = ([1, 97], false) := by simp [enc, Brownfield.CS.encW, Brownfield.CS.lab]

/-- `a..` behind two cells: the bytes fit, and the answer is not their number. -/
theorem behind_refused : ∃ n, (X86.runP (PR S2BRan.S4.ilen) n cpuG).rip = 0x500000 ∧ (X86.runP (PR S2BRan.S4.ilen) n cpuG).mem.readN 0x200130000000 8 = 0 ∧
    (X86.runP (PR S2BRan.S4.ilen) n cpuG).mem.readN 0x200120000000 8 = 4294967295 ∧
    (X86.runP (PR S2BRan.S4.ilen) n cpuG).mem.readN 0x200300001000 8 = 1 ∧ (X86.runP (PR S2BRan.S4.ilen) n cpuG).mem.readN 0x200300001008 8 = 97 ∧
    (X86.runP (PR S2BRan.S4.ilen) n cpuG).mem.readN 0x200300001010 8 = 97 := by
  obtain ⟨n, ⟨-, h2, -⟩, hor, hN, -, -⟩ := wvc_ran_behind S2BRan.S4.ilen_ok [97, 46, 46] [] (by decide) (by decide) (by decide) 2 (by decide) (by decide) 1 (by decide) (by decide) (by decide) calledG
  rw [encRefused] at hor
  rcases hor with ⟨-, h4, h5, hc, -⟩ | ⟨hn, -⟩
  · exact ⟨n, h2, h4, h5, hc 0 (by decide), hc 1 (by decide), hN 0 (by decide)⟩
  · exact absurd hn (by decide)

end Brownfield.R1103

#print axioms Brownfield.R1103.behind_done
#print axioms Brownfield.R1103.behind_refused
