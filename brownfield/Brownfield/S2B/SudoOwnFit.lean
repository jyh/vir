/-
  Row 1129 (PREDICTIONS-SUDO-OWN-FIT): A HIT THAT FITS, AT THE SIZE THAT sudo's CALLER COMPUTES, ON THE MACHINE. The packed loop of sudo 1.9.5p1 (CVE-2021-3156) is called on the one argument `\`, with two NULs behind its own, and a `user_args` of TWO cells, the argument's byte and its NUL. The argument is hit (it ends in a backslash that nothing escapes), one pass has the text NUL, space, and that text fits the two cells.
  - `own_fit_input`: the four facts of the input, of the specification alone.
  - `p1_own_fit_pair`: on the one machine `cpuF`, compiled without checks and compiled with them, the program is back with the status of a normal return and the answer 1; the two cells of the buffer hold NUL and NUL, where the right text is `\` and NUL; the cell behind the buffer holds its pattern. The checks do not fire (in the line-by-line model of the pin check no access leaves a buffer; no theorem states the accesses of this run).
  - Three sentences of the machine shown FALSE (the statements of attempts/SudoOwnFitReds.lean).
  What it does NOT say: anything "for every input" (one closed call; row 1124 asks the general sentence); that a hit at the caller's size fits in general (it does not: `p1_closed_short_pair` is a hit at the same size that does not fit, and the difference is the byte behind the argument's NUL, 0 here and `a` there); anything of an input whose two cells behind the argument are not NULs; anything of the whole of `set_cmnd`; anything of a machine that is STOPPED at the caller's address, which is no return.
-/
import Brownfield.S2B.SudoShortOnly
import Brownfield.S2B.RanArgs

namespace Brownfield.S2BSudoF
open VIRC
open Brownfield.SP1 (p1Out hitsBug)
open Brownfield.S2BRan (Called)
open Brownfield.S2BRanC (p1c_ran)
open Brownfield.S2BArgs (packed spaced)
open Brownfield.S2BSudoS (cpuT p1u_ran PRs_none PRc_none)
open Brownfield.S2BRanS (s4len15)
open Brownfield.BackOnce (back_unique)
open Brownfield

/-! ## 1. The input -/

/-- The one argument `\` is hit; packed, with two NULs behind it, it is the four cells of `from`; sudo's caller computes two cells for it; the right text is `\` and NUL. -/
theorem own_fit_input : hitsBug [92] = true ∧ packed [[92]] ++ [0, 0] = [92, 0, 0, 0] ∧ (packed [[92]]).length = 2 ∧ (spaced [[92]]).dropLast ++ [0] = [92, 0] :=
  ⟨by decide, by decide, by decide, by decide⟩

/-- SudoShort.lean's machine `cpuT` with ONE cell of `from` changed: the third holds a NUL in place of `a`. So `from` is `\` NUL NUL NUL, `user_args` has TWO cells, the cells of `user_args` and those behind it hold 0x77 and the cell of the status a pattern. -/
def cpuF : X86.Cpu := { cpuT with mem := cpuT.mem.writeN 0x200200001010 0 8 }

theorem calledF : Called [92, 0, 0, 0] 2 0x500000 cpuF where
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

/-- With one argument asked for, one pass over `\` NUL NUL NUL has the text NUL, space: two bytes. -/
theorem textF : p1Out [92, 0, 0, 0] (BitVec.ofInt 64 1).toNat = some [0, 32] := by decide

/-! ## 2. With and without checks, on one machine -/

/-- **`\` NUL NUL NUL, one argument, in TWO cells, with and without checks, on the one machine `cpuF`.** Before the call the cell of the status holds its pattern, and the two cells of the buffer and the one behind them hold 0x77. Without checks and with them the machine is back (not stopped, at the caller's address, the stack pointer above the return address) with the status of a normal return and the answer 1; the two cells of the buffer hold NUL and NUL; the cell behind the buffer holds 0x77 still. -/
theorem p1_own_fit_pair :
    (cpuF.mem.readN 0x200130000000 8 = 0xA5A5A5A5A5A5A5A5 ∧ cpuF.mem.readN 0x200300001000 8 = 0x77 ∧ cpuF.mem.readN 0x200300001008 8 = 0x77 ∧ cpuF.mem.readN 0x200300001010 8 = 0x77) ∧
    (∃ n, ((X86.runP (S2BRan.PR S2BRan.S4.ilen 2 1) n cpuF).stopped = false ∧ (X86.runP (S2BRan.PR S2BRan.S4.ilen 2 1) n cpuF).rip = 0x500000 ∧ (X86.runP (S2BRan.PR S2BRan.S4.ilen 2 1) n cpuF).regs.get .rsp = 0x200110100000) ∧
      (X86.runP (S2BRan.PR S2BRan.S4.ilen 2 1) n cpuF).mem.readN 0x200130000000 8 = 0 ∧ (X86.runP (S2BRan.PR S2BRan.S4.ilen 2 1) n cpuF).mem.readN 0x200120000000 8 = 1 ∧
      (X86.runP (S2BRan.PR S2BRan.S4.ilen 2 1) n cpuF).mem.readN 0x200300001000 8 = 0 ∧ (X86.runP (S2BRan.PR S2BRan.S4.ilen 2 1) n cpuF).mem.readN 0x200300001008 8 = 0 ∧
      (X86.runP (S2BRan.PR S2BRan.S4.ilen 2 1) n cpuF).mem.readN 0x200300001010 8 = 0x77) ∧
    ∃ n, ((X86.runP (S2BRanC.PR S2BRan.S4.ilen 2 1) n cpuF).stopped = false ∧ (X86.runP (S2BRanC.PR S2BRan.S4.ilen 2 1) n cpuF).rip = 0x500000 ∧ (X86.runP (S2BRanC.PR S2BRan.S4.ilen 2 1) n cpuF).regs.get .rsp = 0x200110100000) ∧
      (X86.runP (S2BRanC.PR S2BRan.S4.ilen 2 1) n cpuF).mem.readN 0x200130000000 8 = 0 ∧ (X86.runP (S2BRanC.PR S2BRan.S4.ilen 2 1) n cpuF).mem.readN 0x200120000000 8 = 1 ∧
      (X86.runP (S2BRanC.PR S2BRan.S4.ilen 2 1) n cpuF).mem.readN 0x200300001000 8 = 0 ∧ (X86.runP (S2BRanC.PR S2BRan.S4.ilen 2 1) n cpuF).mem.readN 0x200300001008 8 = 0 ∧
      (X86.runP (S2BRanC.PR S2BRan.S4.ilen 2 1) n cpuF).mem.readN 0x200300001010 8 = 0x77 := by
  refine ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, ?_, ?_⟩
  · obtain ⟨n, h2, h4, h5, -, hc, hB, -, -⟩ := p1u_ran S2BRan.S4.ilen_ok 2 1 (by decide) (by decide) (by decide) [92, 0, 0, 0] (by decide) (by decide) 2 (by decide) (by decide) 1 (by decide) (by decide) [0, 32] textF (by decide) calledF
    exact ⟨n, h2, h4, h5, hc 0 (by decide), hc 1 (by decide), (hB 2 (by decide) (by decide)).trans (by decide +kernel)⟩
  · obtain ⟨n, b1, hor, -, -, hB⟩ := p1c_ran S2BRan.S4.ilen_ok 2 1 (by decide) (by decide) (by decide) [92, 0, 0, 0] (by decide) (by decide) (by decide) 2 (by decide) (by decide) 1 (by decide) (by decide) (by decide) calledF
    rcases hor with ⟨S', hS', -, b2, b3, -, hcell, -⟩ | ⟨hno, -⟩
    · have e : S' = [0, 32] := Option.some.inj (hS'.symm.trans textF)
      subst e
      exact ⟨n, b1, b2, b3, hcell 0 (by decide), hcell 1 (by decide), (hB 0 (by decide)).trans (by decide +kernel)⟩
    · exact (hno ⟨[0, 32], textF, by decide⟩).elim

/-! ## 3. Three false sentences of the machine (the statements of R1 to R3 in attempts/SudoOwnFitReds.lean) -/

/-- **FALSE: "`\` NUL NUL NUL in two cells, without checks: the machine is back and the cell behind the buffer holds a NUL."** It is back at one number of steps, and there the cell holds its pattern. (Of the 2^20 cells behind the buffer each holds what it held: `p1_own_fit_wide`, SudoOwnFitWide.lean.) -/
theorem own_fit_cell_false : ¬ ∃ n, ((X86.runP (S2BRan.PR S2BRan.S4.ilen 2 1) n cpuF).stopped = false ∧ (X86.runP (S2BRan.PR S2BRan.S4.ilen 2 1) n cpuF).rip = 0x500000) ∧
    (X86.runP (S2BRan.PR S2BRan.S4.ilen 2 1) n cpuF).mem.readN 0x200300001010 8 = 0 := by
  rintro ⟨m, hb, hc⟩
  obtain ⟨-, ⟨n, ⟨a1, a2, -⟩, -, -, -, -, a3⟩, -⟩ := p1_own_fit_pair
  have e : m = n := back_unique (PRs_none 2 1 s4len15 (by decide)) hb ⟨a1, a2⟩
  subst e
  exact absurd (a3.symm.trans hc) (by decide)

/-- **FALSE: "`\` NUL NUL NUL in two cells, with checks: the machine is back with the status FAULT."** It is back at one number of steps, and there the status is that of a normal return: the argument is hit, and no check fires. -/
theorem own_fit_fault_false : ¬ ∃ n, ((X86.runP (S2BRanC.PR S2BRan.S4.ilen 2 1) n cpuF).stopped = false ∧ (X86.runP (S2BRanC.PR S2BRan.S4.ilen 2 1) n cpuF).rip = 0x500000) ∧
    (X86.runP (S2BRanC.PR S2BRan.S4.ilen 2 1) n cpuF).mem.readN 0x200130000000 8 = 1 := by
  rintro ⟨m, hb, hc⟩
  obtain ⟨-, -, n, ⟨b1, b2, -⟩, b3, -⟩ := p1_own_fit_pair
  have e : m = n := back_unique (PRc_none 2 1 s4len15 (by decide)) hb ⟨b1, b2⟩
  subst e
  exact absurd (b3.symm.trans hc) (by decide)

/-- **FALSE: "`\` NUL NUL NUL in two cells, with checks: the machine is back and the first cell of the buffer holds the backslash, as the right text has it."** It is back at one number of steps, and there the cell holds a NUL: the normal return of the checked program does not say that the text is right. -/
theorem own_fit_right_false : ¬ ∃ n, ((X86.runP (S2BRanC.PR S2BRan.S4.ilen 2 1) n cpuF).stopped = false ∧ (X86.runP (S2BRanC.PR S2BRan.S4.ilen 2 1) n cpuF).rip = 0x500000) ∧
    (X86.runP (S2BRanC.PR S2BRan.S4.ilen 2 1) n cpuF).mem.readN 0x200300001000 8 = 92 := by
  rintro ⟨m, hb, hc⟩
  obtain ⟨-, -, n, ⟨b1, b2, -⟩, -, -, b3, -⟩ := p1_own_fit_pair
  have e : m = n := back_unique (PRc_none 2 1 s4len15 (by decide)) hb ⟨b1, b2⟩
  subst e
  exact absurd (b3.symm.trans hc) (by decide)

end Brownfield.S2BSudoF

#print axioms Brownfield.S2BSudoF.own_fit_input
#print axioms Brownfield.S2BSudoF.calledF
#print axioms Brownfield.S2BSudoF.textF
#print axioms Brownfield.S2BSudoF.p1_own_fit_pair
#print axioms Brownfield.S2BSudoF.own_fit_cell_false
#print axioms Brownfield.S2BSudoF.own_fit_fault_false
#print axioms Brownfield.S2BSudoF.own_fit_right_false
