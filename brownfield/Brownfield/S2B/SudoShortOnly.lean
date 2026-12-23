/-
  Row 1113 (PREDICTIONS-SUDO-SHORT, SS6): FIVE SENTENCES ABOUT THE PACKED LOOP OF sudo 1.9.5p1 THAT ARE FALSE, each with its proof; they are the statements of the five mutants of attempts/SudoShortReds.lean. A red there is then more than "this proof term does not fit": no proof exists.
  - `PRs_none`, `PRc_none`: the loop compiled without checks, and compiled with them, has no instruction below its base 0x200000000000, for any `size` and k. 0x500000, the return address of the closed machines `cpuT` and `cpu0` (s4/'s runner returns into its own code), is below it, so by CaresOwnOnly.lean's `back_unique` the machine is back there at one number of steps at most.
  - `p1_closed_fit_pair`: the input of SudoShort.lean's closed call, `\` NUL `a` NUL with one argument, in FOUR cells, where its text of three bytes FITS (RanUp.lean's machine `cpu0`): both programs come back with the status of a normal return, and the fourth cell of the buffer, behind the text, holds its pattern.
  - One sentence of the specification and four of the machine, shown false.
  What it does NOT say: anything "for every input" of the machine (the four are about two closed calls, `cpuT` and `cpu0`); anything of a caller whose address lies inside the program; anything of a machine that is STOPPED at the caller's address, which is no return.
-/
import Brownfield.S2B.SudoShort
import Brownfield.S2B.CaresOwnOnly

namespace Brownfield.SP1

/-- **FALSE: "a text is SHORTER than the cells it was read from."** With no argument asked for the text is empty, and so may the cells be. -/
theorem text_lt_false : ¬ ∀ (l : List Nat) (k : Nat) (S : List Nat), p1Out l k = some S → S.length < l.length := by
  intro h
  have e := h [] 0 [] (p1Out_zero [])
  exact absurd e (by decide)

end Brownfield.SP1

namespace Brownfield.S2BSudoS
open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB Brownfield.STU Brownfield.BB Brownfield.S2BX
open Brownfield.S2BRan (base cpu0)
open Brownfield.S2BRanC (p1c_ran)
open Brownfield.S2BRanS (asm_at_ge s4len15)
open Brownfield.BackOnce (back_unique)
open Brownfield

/-- sudo's packed loop compiled without checks has no instruction below its base. -/
theorem PRs_none {ilen : X86.Op → Nat} (size k : Int) (h : ∀ o, ilen o ≤ 15) {a : BitVec 64} (ha : a.toNat < 0x200000000000) : (S2BRan.PR ilen size k).at? a = none := by
  cases hq : (S2BRan.PR ilen size k).at? a with
  | none => rfl
  | some i =>
    have hm : (a, i) ∈ S3.asm (S2BRan.CR ilen size k) base (S3.allCode (S2BRan.CR ilen size k) (lower2T Γp (eTyUp size k) []).2 (lower2T Γp (eTyUp size k) []).1) := X86.at?_mem_at hq
    have hb0 : base.toNat = 0x200000000000 := by decide
    have hb := S2BRan.bytesR_le ilen size k h
    have hge := asm_at_ge _ _ _ (by omega) hm
    exact absurd hge (by omega)

/-- sudo's packed loop compiled with checks has no instruction below its base. -/
theorem PRc_none {ilen : X86.Op → Nat} (size k : Int) (h : ∀ o, ilen o ≤ 15) {a : BitVec 64} (ha : a.toNat < 0x200000000000) : (S2BRanC.PR ilen size k).at? a = none := by
  cases hq : (S2BRanC.PR ilen size k).at? a with
  | none => rfl
  | some i =>
    have hm : (a, i) ∈ S3.asm (S2BRanC.CR ilen size k) base (S3.allCode (S2BRanC.CR ilen size k) (lower2T Γp (eTyUp size k) []).2 (lower2T Γp (eTyUp size k) []).1) := X86.at?_mem_at hq
    have hb0 : base.toNat = 0x200000000000 := by decide
    have hb := S2BRanC.bytesR_le ilen size k h
    have hge := asm_at_ge _ _ _ (by omega) hm
    exact absurd hge (by omega)

/-! ## A closed call that fits -/

/-- **`\` NUL `a` NUL, one argument, in FOUR cells, with and without checks, on the one machine `cpu0`.** The text has three bytes and fits. Both programs are back with the status of a normal return, and the fourth cell of the buffer, which is behind the text, holds its pattern, 0x77. -/
theorem p1_closed_fit_pair : cpu0.mem.readN 0x200300001018 8 = 0x77 ∧
    (∃ n, ((X86.runP (S2BRan.PR S2BRan.S4.ilen 2 1) n cpu0).stopped = false ∧ (X86.runP (S2BRan.PR S2BRan.S4.ilen 2 1) n cpu0).rip = 0x500000 ∧ (X86.runP (S2BRan.PR S2BRan.S4.ilen 2 1) n cpu0).regs.get .rsp = 0x200110100000) ∧
      (X86.runP (S2BRan.PR S2BRan.S4.ilen 2 1) n cpu0).mem.readN 0x200130000000 8 = 0 ∧ (X86.runP (S2BRan.PR S2BRan.S4.ilen 2 1) n cpu0).mem.readN 0x200300001018 8 = 0x77) ∧
    ∃ n, ((X86.runP (S2BRanC.PR S2BRan.S4.ilen 2 1) n cpu0).stopped = false ∧ (X86.runP (S2BRanC.PR S2BRan.S4.ilen 2 1) n cpu0).rip = 0x500000 ∧ (X86.runP (S2BRanC.PR S2BRan.S4.ilen 2 1) n cpu0).regs.get .rsp = 0x200110100000) ∧
      (X86.runP (S2BRanC.PR S2BRan.S4.ilen 2 1) n cpu0).mem.readN 0x200130000000 8 = 0 ∧ (X86.runP (S2BRanC.PR S2BRan.S4.ilen 2 1) n cpu0).mem.readN 0x200300001018 8 = 0x77 := by
  refine ⟨by decide +kernel, ?_, ?_⟩
  · obtain ⟨n, a1, a2, -, -, -, hB, -, -⟩ := p1u_ran S2BRan.S4.ilen_ok 2 1 (by decide) (by decide) (by decide) [92, 0, 97, 0] (by decide) (by decide) 4 (by decide) (by decide) 1 (by decide) (by decide) [0, 97, 32] textT (by decide) S2BRan.called0
    exact ⟨n, a1, a2, (hB 3 (by decide) (by decide)).trans (by decide +kernel)⟩
  · obtain ⟨n, b1, hor, -, -, -⟩ := p1c_ran S2BRan.S4.ilen_ok 2 1 (by decide) (by decide) (by decide) [92, 0, 97, 0] (by decide) (by decide) (by decide) 4 (by decide) (by decide) 1 (by decide) (by decide) (by decide) S2BRan.called0
    rcases hor with ⟨S', hS', -, b2, -, -, -, hB⟩ | ⟨hno, -⟩
    · have e : S' = [0, 97, 32] := Option.some.inj (hS'.symm.trans textT)
      subst e
      exact ⟨n, b1, b2, (hB 3 (by decide) (by decide)).trans (by decide +kernel)⟩
    · exact (hno ⟨[0, 97, 32], textT, by decide⟩).elim

/-! ## Four false sentences of the machine (the statements of R2 to R5 in attempts/SudoShortReds.lean) -/

/-- **FALSE: "`\` NUL `a` NUL in two cells, without checks: the machine is back and the cell behind the buffer holds its pattern still."** It is back at one number of steps, and there the cell holds a NUL (`p1_closed_short_pair`). -/
theorem short_kept_false : ¬ ∃ n, ((X86.runP (S2BRan.PR S2BRan.S4.ilen 2 1) n cpuT).stopped = false ∧ (X86.runP (S2BRan.PR S2BRan.S4.ilen 2 1) n cpuT).rip = 0x500000) ∧
    (X86.runP (S2BRan.PR S2BRan.S4.ilen 2 1) n cpuT).mem.readN 0x200300001010 8 = 0x77 := by
  rintro ⟨m, hb, hc⟩
  obtain ⟨⟨n, ⟨a1, a2, -⟩, -, a3⟩, -⟩ := p1_closed_short_pair
  have e : m = n := back_unique (PRs_none 2 1 s4len15 (by decide)) hb ⟨a1, a2⟩
  subst e
  exact absurd (a3.symm.trans hc) (by decide)

/-- **FALSE: "`\` NUL `a` NUL in two cells, with checks: the machine is back with the status of a normal return."** It is back at one number of steps, and there the status is FAULT. -/
theorem short_chk_ok_false : ¬ ∃ n, ((X86.runP (S2BRanC.PR S2BRan.S4.ilen 2 1) n cpuT).stopped = false ∧ (X86.runP (S2BRanC.PR S2BRan.S4.ilen 2 1) n cpuT).rip = 0x500000) ∧
    (X86.runP (S2BRanC.PR S2BRan.S4.ilen 2 1) n cpuT).mem.readN 0x200130000000 8 = 0 := by
  rintro ⟨m, hb, hc⟩
  obtain ⟨-, n, ⟨b1, b2, -⟩, b3, -⟩ := p1_closed_short_pair
  have e : m = n := back_unique (PRc_none 2 1 s4len15 (by decide)) hb ⟨b1, b2⟩
  subst e
  exact absurd (b3.symm.trans hc) (by decide)

/-- **FALSE: "`\` NUL `a` NUL in four cells, without checks: the machine is back and the fourth cell holds a NUL."** The text fits, and the cell behind it holds its pattern (`p1_closed_fit_pair`). -/
theorem fit_cell_false : ¬ ∃ n, ((X86.runP (S2BRan.PR S2BRan.S4.ilen 2 1) n cpu0).stopped = false ∧ (X86.runP (S2BRan.PR S2BRan.S4.ilen 2 1) n cpu0).rip = 0x500000) ∧
    (X86.runP (S2BRan.PR S2BRan.S4.ilen 2 1) n cpu0).mem.readN 0x200300001018 8 = 0 := by
  rintro ⟨m, hb, hc⟩
  obtain ⟨-, ⟨n, ⟨a1, a2, -⟩, -, a3⟩, -⟩ := p1_closed_fit_pair
  have e : m = n := back_unique (PRs_none 2 1 s4len15 (by decide)) hb ⟨a1, a2⟩
  subst e
  exact absurd (a3.symm.trans hc) (by decide)

/-- **FALSE: "`\` NUL `a` NUL in four cells, with checks: the machine is back with the status FAULT."** The text fits, and the checked program returns normally. -/
theorem fit_fault_false : ¬ ∃ n, ((X86.runP (S2BRanC.PR S2BRan.S4.ilen 2 1) n cpu0).stopped = false ∧ (X86.runP (S2BRanC.PR S2BRan.S4.ilen 2 1) n cpu0).rip = 0x500000) ∧
    (X86.runP (S2BRanC.PR S2BRan.S4.ilen 2 1) n cpu0).mem.readN 0x200130000000 8 = 1 := by
  rintro ⟨m, hb, hc⟩
  obtain ⟨-, -, n, ⟨b1, b2, -⟩, b3, -⟩ := p1_closed_fit_pair
  have e : m = n := back_unique (PRc_none 2 1 s4len15 (by decide)) hb ⟨b1, b2⟩
  subst e
  exact absurd (b3.symm.trans hc) (by decide)

end Brownfield.S2BSudoS

#print axioms Brownfield.SP1.text_lt_false
#print axioms Brownfield.S2BSudoS.PRs_none
#print axioms Brownfield.S2BSudoS.PRc_none
#print axioms Brownfield.S2BSudoS.p1_closed_fit_pair
#print axioms Brownfield.S2BSudoS.short_kept_false
#print axioms Brownfield.S2BSudoS.short_chk_ok_false
#print axioms Brownfield.S2BSudoS.fit_cell_false
#print axioms Brownfield.S2BSudoS.fit_fault_false
