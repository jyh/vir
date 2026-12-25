/-
  Row 1122 (PREDICTIONS-CARES-OWN-2, OX5 and OX6): THE MACHINE IS BACK AT ITS CALLER AT ONE NUMBER OF STEPS AND AT NO OTHER, so a sentence "there is a number of steps at which it is back and the cell holds X" can be shown FALSE.
  Every theorem of CaresOwn.lean and CaresOwnOff.lean says "for some n the machine is back, and at that n ...". Until this file nothing said that a second n with another memory does not exist, so no changed sentence of that form was shown false: the reds of row 1115 on the machine (R4, R5) showed that one proof term did not fit, and no more (the non-author read of row 1115, M1).
  - `back_unique`: for any program and any start: two numbers of steps at which the machine is not stopped and stands at an address where the program has no instruction are equal. (A machine that stands there stops at its next step, and a stopped machine stays stopped: `runP_stuck`, copied from StepsMop.lean, which this file's imports do not hold.)
  - `PRu_none`, `PR_none`: the two compiled name writers have no instruction below their base 0x200000000000. 0x500000, the return address of the closed machines `cpuO` and `cpuN` and of s4/'s step interpreters, is below it (s4/run_cares.c returns into its own code).
  - Four sentences of the machine that are FALSE, each with its proof: the statements of the last four mutants of attempts/CaresOwnOffReds.lean.
  What it does NOT say: anything of a caller whose address lies inside the program (then the program runs on, and `back_unique` has no premise), or above its end (the two `_none` lemmas are for addresses below its base); anything of a state that is STOPPED at the caller's address, which is no return.
-/
import Brownfield.S2B.CaresOwnOff

namespace Brownfield.BackOnce
open X86

/-- StepsMop.lean's `halt_stop`, copied by script. -/
theorem halt_stop (s : Cpu) (e : MsErr) : (s.halt e).stopped = true := by
  unfold Cpu.halt Cpu.stopped; cases h : s.ms <;> simp [h]

/-- StepsMop.lean's `runP_stuck`, copied by script: a machine that stands where the program has no instruction is stopped after any step. -/
theorem runP_stuck {p : Program} {s : Cpu} {n : Nat} (h : p.at? s.rip = none) (hr : (runP p n s).stopped = false) : n = 0 := by
  cases n with
  | zero => rfl
  | succ n =>
    have hs : (stepP p s).stopped = true := by
      unfold stepP
      split
      · assumption
      · rw [h]; exact halt_stop _ _
    rw [runP_succ, runP_stopped _ _ _ hs, hs] at hr; cases hr

/-- **`back_unique`: THE MACHINE STANDS, NOT STOPPED, AT AN ADDRESS WITHOUT AN INSTRUCTION AT ONE NUMBER OF STEPS AT MOST.** -/
theorem back_unique {p : Program} {s : Cpu} {a : BitVec 64} (ha : p.at? a = none) {m n : Nat}
    (hm : (runP p m s).stopped = false ∧ (runP p m s).rip = a) (hn : (runP p n s).stopped = false ∧ (runP p n s).rip = a) : m = n := by
  rcases Nat.le_total m n with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    have hk : k = 0 := by
      apply runP_stuck (p := p) (s := runP p m s) (n := k)
      · rw [hm.2]; exact ha
      · rw [← runP_add]; exact hn.1
    omega
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    have hk : k = 0 := by
      apply runP_stuck (p := p) (s := runP p n s) (n := k)
      · rw [hn.2]; exact ha
      · rw [← runP_add]; exact hm.1
    omega

end Brownfield.BackOnce

namespace Brownfield.S2BRanS
open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB Brownfield.STU Brownfield.BB Brownfield.S2BX
open Brownfield.S2BRan (base)
open Brownfield.S2BRanH (PRu CRu bytesU_le)
open Brownfield.BackOnce (back_unique)
open Brownfield

/-- Every address that a placed list defines is at or behind its start, when the list does not wrap (the other side of X86Concrete.lean's `asm_at_le`, whose proof this is, copied by script). -/
theorem asm_at_ge (C : S3.Ctx3) (pc : W) (l : List S3.AI) (hpc : pc.toNat + S3.bytes C l < 2 ^ 64)
    {a : W} {i : X86.Instr} (hm : (a, i) ∈ S3.asm C pc l) : pc.toNat ≤ a.toNat := by
  obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp hm
  have hj' : j < l.length := by rwa [S3.asm_length] at hj
  rw [S3.asm_getElem C pc l j hj'] at he
  have ha : S3.addrAt C pc l j = a := congrArg Prod.fst he
  subst ha
  have hle := S3.bytes_take_le C l j
  simp only [S3.addrAt, BitVec.toNat_add, BitVec.toNat_ofNat]
  have := pc.isLt
  omega

/-- The name writer compiled without checks has no instruction below its base. -/
theorem PRu_none {ilen : X86.Op → Nat} (h : ∀ o, ilen o ≤ 15) {a : BitVec 64} (ha : a.toNat < 0x200000000000) : (PRu ilen).at? a = none := by
  cases hq : (PRu ilen).at? a with
  | none => rfl
  | some i =>
    have hm : (a, i) ∈ S3.asm (CRu ilen) base (S3.allCode (CRu ilen) (lower2T Γw eTyW []).2 (lower2T Γw eTyW []).1) := X86.at?_mem_at hq
    have hb0 : base.toNat = 0x200000000000 := by decide
    have hb := bytesU_le ilen h
    have hge := asm_at_ge _ _ _ (by omega) hm
    exact absurd hge (by omega)

/-- The name writer compiled with checks has no instruction below its base. -/
theorem PR_none {ilen : X86.Op → Nat} (h : ∀ o, ilen o ≤ 15) {a : BitVec 64} (ha : a.toNat < 0x200000000000) : (S2BRanE.PR ilen).at? a = none := by
  cases hq : (S2BRanE.PR ilen).at? a with
  | none => rfl
  | some i =>
    have hm : (a, i) ∈ S3.asm (S2BRanE.CR ilen) base (S3.allCode (S2BRanE.CR ilen) (lower2T Γw eTyW []).2 (lower2T Γw eTyW []).1) := X86.at?_mem_at hq
    have hb0 : base.toNat = 0x200000000000 := by decide
    have hb := S2BRanE.bytesR_le ilen h
    have hge := asm_at_ge _ _ _ (by omega) hm
    exact absurd hge (by omega)

theorem s4len15 (o : X86.Op) : S2BRan.S4.ilen o ≤ 15 := (S2BRan.S4.ilen_ok o).2

/-! ## Four false sentences (the statements of R4 to R7 in attempts/CaresOwnOffReds.lean) -/

/-- **FALSE: "`\.` in two cells, without checks: the machine is back and the cell behind the buffer holds its pattern still."** It is back at one number of steps, and there the cell holds 0 (`wv_own_closed`). -/
theorem own_kept_false : ¬ ∃ n, ((X86.runP (PRu S2BRan.S4.ilen) n cpuO).stopped = false ∧ (X86.runP (PRu S2BRan.S4.ilen) n cpuO).rip = 0x500000) ∧
    (X86.runP (PRu S2BRan.S4.ilen) n cpuO).mem.readN 0x200300001010 8 = 0xA5A5A5A5A5A5A5A5 := by
  rintro ⟨m, hb, hc⟩
  obtain ⟨-, ⟨n, ⟨a1, a2, -⟩, -, -, -, -, a6, -⟩, -⟩ := wv_own_closed
  have e : m = n := back_unique (PRu_none s4len15 (by decide)) hb ⟨a1, a2⟩
  subst e
  exact absurd (a6.symm.trans hc) (by decide)

/-- **FALSE: "`\.` in two cells, with checks: the machine is back with the status of a normal return."** It is back at one number of steps, and there the status is FAULT. -/
theorem own_chk_ok_false : ¬ ∃ n, ((X86.runP (S2BRanE.PR S2BRan.S4.ilen) n cpuO).stopped = false ∧ (X86.runP (S2BRanE.PR S2BRan.S4.ilen) n cpuO).rip = 0x500000) ∧
    (X86.runP (S2BRanE.PR S2BRan.S4.ilen) n cpuO).mem.readN 0x200130000000 8 = 0 := by
  rintro ⟨m, hb, hc⟩
  obtain ⟨-, -, n, ⟨b1, b2, -⟩, b4, -⟩ := wv_own_closed
  have e : m = n := back_unique (PR_none s4len15 (by decide)) hb ⟨b1, b2⟩
  subst e
  exact absurd (b4.symm.trans hc) (by decide)

/-- **FALSE: "`a` in three cells, without checks: the machine is back and the cell behind the buffer holds a 0."** Off the bug the cell holds its pattern (`wv_own_off_closed`). -/
theorem off_zero_false : ¬ ∃ n, ((X86.runP (PRu S2BRan.S4.ilen) n cpuN).stopped = false ∧ (X86.runP (PRu S2BRan.S4.ilen) n cpuN).rip = 0x500000) ∧
    (X86.runP (PRu S2BRan.S4.ilen) n cpuN).mem.readN 0x200300001018 8 = 0 := by
  rintro ⟨m, hb, hc⟩
  obtain ⟨-, ⟨n, ⟨a1, a2, -⟩, -, -, -, -, -, a7⟩, -⟩ := wv_own_off_closed
  have e : m = n := back_unique (PRu_none s4len15 (by decide)) hb ⟨a1, a2⟩
  subst e
  exact absurd (a7.symm.trans hc) (by decide)

/-- **FALSE: "`a` in three cells, with checks: the machine is back with the status FAULT."** Off the bug the checked program returns normally. -/
theorem off_fault_false : ¬ ∃ n, ((X86.runP (S2BRanE.PR S2BRan.S4.ilen) n cpuN).stopped = false ∧ (X86.runP (S2BRanE.PR S2BRan.S4.ilen) n cpuN).rip = 0x500000) ∧
    (X86.runP (S2BRanE.PR S2BRan.S4.ilen) n cpuN).mem.readN 0x200130000000 8 = 1 := by
  rintro ⟨m, hb, hc⟩
  obtain ⟨-, -, n, ⟨b1, b2, -⟩, b4, -⟩ := wv_own_off_closed
  have e : m = n := back_unique (PR_none s4len15 (by decide)) hb ⟨b1, b2⟩
  subst e
  exact absurd (b4.symm.trans hc) (by decide)

end Brownfield.S2BRanS

#print axioms Brownfield.BackOnce.back_unique
#print axioms Brownfield.S2BRanS.PRu_none
#print axioms Brownfield.S2BRanS.PR_none
#print axioms Brownfield.S2BRanS.own_kept_false
#print axioms Brownfield.S2BRanS.own_chk_ok_false
#print axioms Brownfield.S2BRanS.off_zero_false
#print axioms Brownfield.S2BRanS.off_fault_false
