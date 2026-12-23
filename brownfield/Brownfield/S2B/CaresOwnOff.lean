/-
  Row 1122 (PREDICTIONS-CARES-OWN-2, OX2 to OX4): THE OTHER HALF OF CaresOwn.lean, ON THE MACHINE: a name that is OFF the bug of CVE-2016-5180, in a buffer of the size that c-ares 1.11.0 itself counts for it. Until this file the half off the bug was a sentence of the specification alone (`enc_le`), and the pair "one cell behind the buffer on the bug, none off it, on the machine" was prose (the non-author read of row 1115, its question 3).
  - `cntL_le2`: the count is at most the name's bytes and two. `wv_own_off` needs it: the buffer of `cntL nm` cells is then below 2^20 cells.
  - `wv_own_off`: both programs, with and without checks, come back with a normal return; the bytes of the specification stand in the buffer, and every cell from their end to M cells behind the buffer is as it was. So no cell behind the buffer is changed, among the M that the theorem names.
  - `wv_own_off_closed`: a closed call: the name `a` in the THREE cells that the count gives it, on a machine whose status cell and buffer hold a pattern.
  - Three sentences of the specification that are FALSE, each with its proof: the statements of the first three mutants of attempts/CaresOwnOffReds.lean.
  ON THE BUG means `endsEscL nm`: the writer ACCEPTS the name (no empty label, no label over 63 bytes) and the name ends on an escaped '.' (no closing dot behind it). A name that ends on an escaped '.' and is refused, as `.\.`, is OFF the bug, and this file speaks of it.
  What it does NOT say: what `wv_own_size` does not say, and less than `wvu_ran` and `wvc_ran` in one thing: the name's own cells and the 512 cells in front of the buffer are left out here (they are in those two theorems). Nothing of a cell further than M behind the buffer, with M at most 2^20; nothing of the program's own stack and work cells.
-/
import Brownfield.S2B.CaresOwn

namespace Brownfield.CR
open Brownfield.CS (enc)

/-- The count of the loop is at most the bytes (GreenCaresWholeJS4c1.lean's `lc_le`, which this file's imports do not hold; copied by script). -/
theorem lc_len : ∀ (n : Nat) (s : List Nat), s.length ≤ n → CK.lc s ≤ s.length
  | _, [], _ => by simp [CK.lc]
  | _, [_], _ => by simp [CK.lc]
  | 0, _ :: _ :: _, hn => by simp at hn
  | n + 1, b :: c :: r, hn => by
    simp only [List.length_cons] at hn
    by_cases h : b = 92
    · have ih := lc_len n r (by omega)
      have e : CK.lc (b :: c :: r) = 1 + CK.lc r := by simp [CK.lc, h]
      rw [e]
      simp only [List.length_cons]
      omega
    · have ih := lc_len n (c :: r) (by simp only [List.length_cons]; omega)
      have e : CK.lc (b :: c :: r) = 1 + CK.lc (c :: r) := by simp [CK.lc, h]
      rw [e]
      simp only [List.length_cons] at ih ⊢
      omega

/-- The count of c-ares 1.11.0 is at most the name's bytes and two. -/
theorem cntL_le2 (s : List Nat) : cntL s ≤ s.length + 2 := by
  have h := lc_len s.length s (Nat.le_refl _)
  have ht : tl s ≤ 1 := by
    unfold tl
    split <;> omega
  unfold cntL
  omega

/-- The name `a`: its bytes are 1, 97, 0. -/
theorem encA : enc [97] = ([1, 97, 0], true) := by simp [enc, Brownfield.CS.encW, Brownfield.CS.lab]

/-- Its count is 3: the bytes fit. -/
theorem cnt_a : cntL [97] = 3 := by simp [cntL, tl, lastB, CK.lc]

/-- `a` is off the bug. -/
theorem off_a : ¬ endsEscL [97] := by simp [endsEscL, endsEscW, Brownfield.CS.lab, escEnd]

/-- The empty name is off the bug. -/
theorem off_nil : ¬ endsEscL ([] : List Nat) := by simp [endsEscL, endsEscW]

/-! ## Three false sentences (the statements of R1, R2 and R3 in attempts/CaresOwnOffReds.lean) -/

/-- **FALSE: "on the bug the bytes fit the count."** `\.` has three bytes and the count 2. -/
theorem fits_false : ¬ ∀ s : List Nat, endsEscL s → (enc s).1.length = cntL s := fun h => by
  have e := h [92, 46] on_dot
  rw [Brownfield.S2BRanE.encDot, cnt_dot] at e
  exact absurd e (by decide)

/-- **FALSE: "on the bug the last of the WRITTEN bytes is a '.'."** The last byte written for `\.` is 0 (the name's own last byte is a '.'). -/
theorem last_dot_false : ¬ ∀ s : List Nat, endsEscL s → lastB (enc s).1 = some 46 := fun h => by
  have e := h [92, 46] on_dot
  rw [Brownfield.S2BRanE.encDot] at e
  exact absurd e (by simp [lastB])

/-- **FALSE: "off the bug the bytes are more than the count."** They are not for the empty name, and by `enc_le` for no name off the bug. -/
theorem off_more_false : ¬ ∀ s : List Nat, ¬ endsEscL s → cntL s < (enc s).1.length := fun h => by
  have e := h [] off_nil
  have e' := enc_le [] off_nil
  omega

end Brownfield.CR

namespace Brownfield.S2BRanS
open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB Brownfield.STU Brownfield.BB Brownfield.S2BX
open Brownfield.CS (enc)
open Brownfield.CR (endsEscL cntL enc_le cntL_le2 encA cnt_a off_a)
open Brownfield.S2BRan (Called)
open Brownfield.S2BRanH (PRu)
open Brownfield

/-- **`wv_own_off`: THE NAME WRITER OF c-ares 1.11.0 IN A BUFFER OF THE SIZE THAT THE LIBRARY'S OWN COUNT GIVES, FOR EVERY NAME OFF THE BUG OF CVE-2016-5180.** nm is any list of bytes without a NUL that is not `endsEscL` (the writer refuses it, or the name does not end on an escaped '.'), r any bytes behind its NUL; the call says that the buffer has `cntL nm` cells.
The bytes of the specification are at most `cntL nm`. Compiled without checks, and compiled with checks, the program comes back with the status of a normal return and the answer of `wvu_ran` (the number of the bytes, or 4294967295 where the name is refused); the bytes stand in the cells from the buffer's start, and every cell from their end to M cells behind the buffer's end is as it was. "Comes back" is what it is in `wvu_ran`: not stopped, at the caller's address, the stack pointer above the return address.
It says LESS than `wvu_ran` and `wvc_ran`, from which it is taken, in this: the name's cells and the 512 cells in front of the buffer are not named here. -/
theorem wv_own_off {ilen : X86.Op → Nat} (hlen : ∀ o, 1 ≤ ilen o ∧ ilen o ≤ 15) (nm r : List Nat) (h0 : ∀ b ∈ nm, b ≠ 0 ∧ b < 256) (hr : ∀ b ∈ r, b < 256)
    (hl2 : (nm ++ 0 :: r).length < 2 ^ 20) (hoff : ¬ endsEscL nm) (M : Nat) (hM : 0 < M) (hM2 : M ≤ 2 ^ 20)
    {ret0 : W} (hret : X86.canonical ret0 = true) {s : X86.Cpu} (h : Called (nm ++ 0 :: r) (cntL nm) ret0 s) :
    (enc nm).1.length ≤ cntL nm ∧
    (∃ n, ((X86.runP (PRu ilen) n s).stopped = false ∧ (X86.runP (PRu ilen) n s).rip = ret0 ∧ (X86.runP (PRu ilen) n s).regs.get .rsp = 0x200110100000) ∧
      (X86.runP (PRu ilen) n s).mem.readN 0x200130000000 8 = 0 ∧
      (X86.runP (PRu ilen) n s).mem.readN 0x200120000000 8 = (if (enc nm).2 = true then BitVec.ofNat 64 (enc nm).1.length else 0xFFFFFFFF) ∧
      (∀ i : Nat, i < (enc nm).1.length → (X86.runP (PRu ilen) n s).mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 i)) 8 = BitVec.ofNat 64 ((enc nm).1.getD i 0)) ∧
      ∀ i : Nat, (enc nm).1.length ≤ i → i < cntL nm + M → (X86.runP (PRu ilen) n s).mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 i)) 8 = s.mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 i)) 8) ∧
    ∃ n, ((X86.runP (S2BRanE.PR ilen) n s).stopped = false ∧ (X86.runP (S2BRanE.PR ilen) n s).rip = ret0 ∧ (X86.runP (S2BRanE.PR ilen) n s).regs.get .rsp = 0x200110100000) ∧
      (X86.runP (S2BRanE.PR ilen) n s).mem.readN 0x200130000000 8 = 0 ∧
      (X86.runP (S2BRanE.PR ilen) n s).mem.readN 0x200120000000 8 = (if (enc nm).2 = true then BitVec.ofNat 64 (enc nm).1.length else 0xFFFFFFFF) ∧
      (∀ i : Nat, i < (enc nm).1.length → (X86.runP (S2BRanE.PR ilen) n s).mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 i)) 8 = BitVec.ofNat 64 ((enc nm).1.getD i 0)) ∧
      ∀ i : Nat, (enc nm).1.length ≤ i → i < cntL nm + M → (X86.runP (S2BRanE.PR ilen) n s).mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 i)) 8 = s.mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 i)) 8 := by
  have hle := enc_le nm hoff
  have hll : (nm ++ 0 :: r).length = nm.length + (r.length + 1) := by rw [List.length_append, List.length_cons]
  have hc2 := cntL_le2 nm
  have hu : 0 < cntL nm := by unfold cntL; omega
  have hu2 : cntL nm ≤ 2 ^ 20 := by omega
  have hmax : max (cntL nm) (enc nm).1.length = cntL nm := Nat.max_eq_left hle
  refine ⟨hle, ?_, ?_⟩
  · obtain ⟨n, a1, a2, a3, a4, a5, -, -⟩ := wvu_ran hlen nm r h0 hr hl2 (cntL nm) hu hu2 M hM hM2 hret h
    exact ⟨n, a1, a2, a3, a4, fun i h1 h2 => a5 i h1 (by rw [hmax]; exact h2)⟩
  · obtain ⟨n, b1, hor, -, hB⟩ := S2BRanE.wvc_ran hlen nm r h0 hr (Nat.le_of_lt hl2) (cntL nm) hu hu2 M hM hM2 hret h
    rcases hor with ⟨-, b2, b3, b4, b5, -⟩ | ⟨hc, -⟩
    · refine ⟨n, b1, b2, b3, b4, fun i h1 h2 => ?_⟩
      by_cases hi : i < cntL nm
      · exact b5 i h1 hi
      · have e := hB (i - cntL nm) (by omega)
        rw [show cntL nm + (i - cntL nm) = i by omega] at e
        exact e
    · exact absurd hc (by omega)

/-! ## A closed call -/

/-- RanEvc.lean's machine with the name `a` in place of `\.`: 97 and its NUL in the name's cells, the call's second word 2, a buffer of THREE cells, the count of c-ares 1.11.0 for this name (`cnt_a`), and a pattern in the cell of the status. The four cells from the buffer's start hold their pattern, the fourth is the cell behind the buffer. -/
def cpuN : X86.Cpu := { S2BRanE.cpuD 3 with mem := (S2BRanE.cpuD 3).mem.writeN 0x200130000000 0xA5A5A5A5A5A5A5A5 8 |>.writeN 0x200200001000 97 8 |>.writeN 0x200200001008 0 8 |>.writeN 0x2001000FFFE8 2 8 }

theorem calledN : Called ([97] ++ 0 :: []) 3 0x500000 cpuN where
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

/-- **`a` in the three cells that the library's count gives it, with and without checks, on the one machine `cpuN`.** The status cell and the cell behind the buffer held a pattern. Both programs are back with a normal return and the answer 3; the buffer holds 1, 97 and 0, and the cell behind the buffer holds its pattern. -/
theorem wv_own_off_closed : (cpuN.mem.readN 0x200130000000 8 = 0xA5A5A5A5A5A5A5A5 ∧ cpuN.mem.readN 0x200300001018 8 = 0xA5A5A5A5A5A5A5A5) ∧
    (∃ n, ((X86.runP (PRu S2BRan.S4.ilen) n cpuN).stopped = false ∧ (X86.runP (PRu S2BRan.S4.ilen) n cpuN).rip = 0x500000 ∧ (X86.runP (PRu S2BRan.S4.ilen) n cpuN).regs.get .rsp = 0x200110100000) ∧
      (X86.runP (PRu S2BRan.S4.ilen) n cpuN).mem.readN 0x200130000000 8 = 0 ∧ (X86.runP (PRu S2BRan.S4.ilen) n cpuN).mem.readN 0x200120000000 8 = 3 ∧
      (X86.runP (PRu S2BRan.S4.ilen) n cpuN).mem.readN 0x200300001000 8 = 1 ∧ (X86.runP (PRu S2BRan.S4.ilen) n cpuN).mem.readN 0x200300001008 8 = 97 ∧
      (X86.runP (PRu S2BRan.S4.ilen) n cpuN).mem.readN 0x200300001010 8 = 0 ∧ (X86.runP (PRu S2BRan.S4.ilen) n cpuN).mem.readN 0x200300001018 8 = 0xA5A5A5A5A5A5A5A5) ∧
    ∃ n, ((X86.runP (S2BRanE.PR S2BRan.S4.ilen) n cpuN).stopped = false ∧ (X86.runP (S2BRanE.PR S2BRan.S4.ilen) n cpuN).rip = 0x500000 ∧ (X86.runP (S2BRanE.PR S2BRan.S4.ilen) n cpuN).regs.get .rsp = 0x200110100000) ∧
      (X86.runP (S2BRanE.PR S2BRan.S4.ilen) n cpuN).mem.readN 0x200130000000 8 = 0 ∧ (X86.runP (S2BRanE.PR S2BRan.S4.ilen) n cpuN).mem.readN 0x200120000000 8 = 3 ∧
      (X86.runP (S2BRanE.PR S2BRan.S4.ilen) n cpuN).mem.readN 0x200300001000 8 = 1 ∧ (X86.runP (S2BRanE.PR S2BRan.S4.ilen) n cpuN).mem.readN 0x200300001008 8 = 97 ∧
      (X86.runP (S2BRanE.PR S2BRan.S4.ilen) n cpuN).mem.readN 0x200300001010 8 = 0 ∧ (X86.runP (S2BRanE.PR S2BRan.S4.ilen) n cpuN).mem.readN 0x200300001018 8 = 0xA5A5A5A5A5A5A5A5 := by
  have hC : Called ([97] ++ 0 :: []) (cntL [97]) 0x500000 cpuN := by
    rw [cnt_a]
    exact calledN
  obtain ⟨-, ⟨n, a1, a2, a3, a4, a5⟩, m, b1, b2, b3, b4, b5⟩ := wv_own_off S2BRan.S4.ilen_ok [97] [] (by decide) (by decide) (by decide) off_a 1 (by decide) (by decide) (by decide) hC
  rw [encA] at a3 a4 a5 b3 b4 b5
  rw [cnt_a] at a5 b5
  exact ⟨⟨by decide +kernel, by decide +kernel⟩,
    ⟨n, a1, a2, a3, a4 0 (by decide), a4 1 (by decide), a4 2 (by decide), (a5 3 (by decide) (by decide)).trans (by decide +kernel)⟩,
    m, b1, b2, b3, b4 0 (by decide), b4 1 (by decide), b4 2 (by decide), (b5 3 (by decide) (by decide)).trans (by decide +kernel)⟩

end Brownfield.S2BRanS

#print axioms Brownfield.CR.cntL_le2
#print axioms Brownfield.CR.fits_false
#print axioms Brownfield.CR.last_dot_false
#print axioms Brownfield.CR.off_more_false
#print axioms Brownfield.S2BRanS.wv_own_off
#print axioms Brownfield.S2BRanS.wv_own_off_closed
