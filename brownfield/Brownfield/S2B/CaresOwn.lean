/-
  Row 1115 (PREDICTIONS-CARES-OWN, OW3 and OW4): THE BUG OF CVE-2016-5180 AT THE SIZE THAT c-ares 1.11.0 ITSELF COUNTS, FOR EVERY NAME THAT HAS IT. The buffer of the call has `cntL nm` cells, the count of the library for the name; the name is on the bug: `endsEscL nm`, which says that the writer ACCEPTS the name (no empty label, no label over 63 bytes) and that the name ends on an escaped '.' (no closing dot behind it). A name that ends on an escaped '.' and is refused, as `.\.`, is not in the set (row 1118's read; the half OFF the bug, on the machine, is `wv_own_off` in CaresOwnOff.lean).
  - `wv_own_size`: the name writer compiled WITHOUT bounds checks comes back with a normal return and the answer `cntL nm + 1`; the buffer holds all of the bytes but the last, and the ONE cell behind the buffer holds a 0; the M cells behind that one are as they were. Compiled WITH checks it comes back with FAULT, and the cell behind the buffer is as it was.
  - `wv_own_closed`: a closed call: `\.` in TWO cells, on a machine whose status cell and buffer hold a pattern.
  It is `wvu_ran` and `wv_overflow_pair` (CaresShort.lean) at Lu = `cntL nm`, with `enc_on` (GreenCaresOn.lean) for the number of the bytes and the last of them.
  What it does NOT say: that the library calls its writer so. The writer is cut out of `ares_create_query`, where the name's bytes are the front of a longer allocation and the function itself writes more bytes after them (RESULTS-CARES-HARM.md); the count is the specification's `cntL`, proved equal to what the counting loop computes (`cntK_eq`, and the older pages for the loop), and here it is given to the call, not computed by the machine. As in `wvu_ran`: nothing of a name that lies behind the buffer, nor of cells that are not the caller's. And LESS than `wvu_ran` in this: the name's own cells and the 512 cells in front of the buffer, which `wvu_ran` says are as they were, are not named here.
-/
import Brownfield.S2B.CaresShort
import Brownfield.GreenCaresOn

namespace Brownfield.S2BRanS
open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB Brownfield.STU Brownfield.BB Brownfield.S2BX
open Brownfield.CS (enc)
open Brownfield.CR (endsEscL cntL enc_on lastB_getD on_dot cnt_dot)
open Brownfield.S2BRan (Called)
open Brownfield.S2BRanE (encDot)
open Brownfield.S2BRanH (PRu)
open Brownfield

/-- **`wv_own_size`: THE NAME WRITER OF c-ares 1.11.0 IN A BUFFER OF THE SIZE THAT THE LIBRARY'S OWN COUNT GIVES, FOR EVERY NAME ON THE BUG OF CVE-2016-5180.** nm is any list of bytes without a NUL that is `endsEscL` (the writer accepts it, and the name ends on an escaped '.' (no closing dot behind it)), r any bytes behind its NUL; the call says that the buffer has `cntL nm` cells.
Compiled without checks the program comes back with the status of a normal return and the answer `cntL nm + 1`: the bytes of the specification fill the buffer, the ONE cell behind it holds a 0, the last byte, and the M cells behind that one are as they were. Compiled with checks it comes back with the status FAULT, and the cell behind the buffer is as it was. "Comes back" is what it is in `wvu_ran`: not stopped, at the caller's address, the stack pointer above the return address. -/
theorem wv_own_size {ilen : X86.Op → Nat} (hlen : ∀ o, 1 ≤ ilen o ∧ ilen o ≤ 15) (nm r : List Nat) (h0 : ∀ b ∈ nm, b ≠ 0 ∧ b < 256) (hr : ∀ b ∈ r, b < 256)
    (hl2 : (nm ++ 0 :: r).length < 2 ^ 20) (hon : endsEscL nm) (M : Nat) (hM : 0 < M) (hM2 : M ≤ 2 ^ 20)
    {ret0 : W} (hret : X86.canonical ret0 = true) {s : X86.Cpu} (h : Called (nm ++ 0 :: r) (cntL nm) ret0 s) :
    (∃ n, ((X86.runP (PRu ilen) n s).stopped = false ∧ (X86.runP (PRu ilen) n s).rip = ret0 ∧ (X86.runP (PRu ilen) n s).regs.get .rsp = 0x200110100000) ∧
      (X86.runP (PRu ilen) n s).mem.readN 0x200130000000 8 = 0 ∧
      (X86.runP (PRu ilen) n s).mem.readN 0x200120000000 8 = BitVec.ofNat 64 (cntL nm + 1) ∧
      (∀ i : Nat, i < cntL nm → (X86.runP (PRu ilen) n s).mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 i)) 8 = BitVec.ofNat 64 ((enc nm).1.getD i 0)) ∧
      (X86.runP (PRu ilen) n s).mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 (cntL nm))) 8 = 0 ∧
      ∀ i : Nat, cntL nm < i → i ≤ cntL nm + M → (X86.runP (PRu ilen) n s).mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 i)) 8 = s.mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 i)) 8) ∧
    ∃ n, ((X86.runP (S2BRanE.PR ilen) n s).stopped = false ∧ (X86.runP (S2BRanE.PR ilen) n s).rip = ret0 ∧ (X86.runP (S2BRanE.PR ilen) n s).regs.get .rsp = 0x200110100000) ∧
      (X86.runP (S2BRanE.PR ilen) n s).mem.readN 0x200130000000 8 = 1 ∧
      (X86.runP (S2BRanE.PR ilen) n s).mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 (cntL nm))) 8 = s.mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 (cntL nm))) 8 := by
  obtain ⟨e1, e2, e3⟩ := enc_on nm hon
  have hll : (nm ++ 0 :: r).length = nm.length + (r.length + 1) := by rw [List.length_append, List.length_cons]
  have hN := enc_le2 nm
  have hu : 0 < cntL nm := by unfold cntL; omega
  have hmax : max (cntL nm) (enc nm).1.length = cntL nm + 1 := by
    rw [e1]
    exact Nat.le_antisymm (Nat.max_le.2 ⟨Nat.le_succ _, Nat.le_refl _⟩) (Nat.le_max_right _ _)
  constructor
  · obtain ⟨n, a1, a2, a3, a4, a5, -, -⟩ := wvu_ran hlen nm r h0 hr hl2 (cntL nm) hu (by omega) M hM hM2 hret h
    rw [if_pos e2, e1] at a3
    have hlast := a4 (cntL nm) (by omega)
    rw [lastB_getD _ _ e3 (cntL nm) e1] at hlast
    exact ⟨n, a1, a2, a3, fun i hi => a4 i (by omega), hlast, fun i h1 h2 => a5 i (by omega) (by rw [hmax]; omega)⟩
  · obtain ⟨-, n, b1, b2, b3⟩ := wv_overflow_pair hlen nm r h0 hr hl2 (cntL nm) hu (by omega) hret h
    exact ⟨n, b1, b2, b3 (cntL nm) (Nat.le_refl _) (by omega)⟩

/-! ## A closed call -/

/-- RanEvc.lean's machine for `\.` with a buffer of TWO cells, the count of c-ares 1.11.0 for this name (`cnt_dot`), and with a pattern in the cell of the status, so that a normal return shows as a write. The bytes of `\.` are 1, 46, 0. -/
def cpuO : X86.Cpu := { S2BRanE.cpuD 2 with mem := (S2BRanE.cpuD 2).mem.writeN 0x200130000000 0xA5A5A5A5A5A5A5A5 8 }

theorem calledO : Called ([92, 46] ++ 0 :: []) 2 0x500000 cpuO where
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

/-- **`\.` in the two cells that the library's count gives it, with and without checks, on the one machine `cpuO`.** The status cell and the cell behind the buffer held a pattern. Without checks the machine is back with a normal return and the answer 3; the buffer holds 1 and 46, the ONE cell behind it a 0, and the cell behind that one its pattern. With checks it is back with the status FAULT and the cell behind the buffer holds its pattern. -/
theorem wv_own_closed : (cpuO.mem.readN 0x200130000000 8 = 0xA5A5A5A5A5A5A5A5 ∧ cpuO.mem.readN 0x200300001010 8 = 0xA5A5A5A5A5A5A5A5) ∧
    (∃ n, ((X86.runP (PRu S2BRan.S4.ilen) n cpuO).stopped = false ∧ (X86.runP (PRu S2BRan.S4.ilen) n cpuO).rip = 0x500000 ∧ (X86.runP (PRu S2BRan.S4.ilen) n cpuO).regs.get .rsp = 0x200110100000) ∧
      (X86.runP (PRu S2BRan.S4.ilen) n cpuO).mem.readN 0x200130000000 8 = 0 ∧ (X86.runP (PRu S2BRan.S4.ilen) n cpuO).mem.readN 0x200120000000 8 = 3 ∧
      (X86.runP (PRu S2BRan.S4.ilen) n cpuO).mem.readN 0x200300001000 8 = 1 ∧ (X86.runP (PRu S2BRan.S4.ilen) n cpuO).mem.readN 0x200300001008 8 = 46 ∧
      (X86.runP (PRu S2BRan.S4.ilen) n cpuO).mem.readN 0x200300001010 8 = 0 ∧ (X86.runP (PRu S2BRan.S4.ilen) n cpuO).mem.readN 0x200300001018 8 = 0xA5A5A5A5A5A5A5A5) ∧
    ∃ n, ((X86.runP (S2BRanE.PR S2BRan.S4.ilen) n cpuO).stopped = false ∧ (X86.runP (S2BRanE.PR S2BRan.S4.ilen) n cpuO).rip = 0x500000 ∧ (X86.runP (S2BRanE.PR S2BRan.S4.ilen) n cpuO).regs.get .rsp = 0x200110100000) ∧
      (X86.runP (S2BRanE.PR S2BRan.S4.ilen) n cpuO).mem.readN 0x200130000000 8 = 1 ∧ (X86.runP (S2BRanE.PR S2BRan.S4.ilen) n cpuO).mem.readN 0x200300001010 8 = 0xA5A5A5A5A5A5A5A5 := by
  have hC : Called ([92, 46] ++ 0 :: []) (cntL [92, 46]) 0x500000 cpuO := by
    rw [cnt_dot]
    exact calledO
  obtain ⟨⟨n, a1, a2, a3, a4, a5, a6⟩, m, b1, b2, b3⟩ := wv_own_size S2BRan.S4.ilen_ok [92, 46] [] (by decide) (by decide) (by decide) on_dot 1 (by decide) (by decide) (by decide) hC
  rw [cnt_dot] at a3 a4 a5 a6 b3
  rw [encDot] at a4
  exact ⟨⟨by decide +kernel, by decide +kernel⟩, ⟨n, a1, a2, a3, a4 0 (by decide), a4 1 (by decide), a5, (a6 3 (by decide) (by decide)).trans (by decide +kernel)⟩, m, b1, b2, b3.trans (by decide +kernel)⟩

end Brownfield.S2BRanS

#print axioms Brownfield.S2BRanS.wv_own_size
#print axioms Brownfield.S2BRanS.wv_own_closed
