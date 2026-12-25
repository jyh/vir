/-
  row 1085 (PREDICTIONS-CARES-NAME, NM4): the end of `wvc_ran_name` implies that of `wvc_ran`, from the same premises. The statement is `wvc_ran`'s text, put in by a script. Nothing imports this file.
-/
import Brownfield.S2B.CaresName

namespace Brownfield.R1085
open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB Brownfield.STU Brownfield.BB
open Brownfield.SL (NoZ)
open Brownfield.SU (put bsN bsR byt)
open Brownfield.CS (enc retC lab_len)
open Brownfield.CP (labsLt)
open Brownfield.S2BRan (base envLo env0 stkLo rsp0 fr ua Called regF regF_at layFr layUa ffL fuS wfR plR clR sepR lookFr lookUa callR)
open Brownfield.S2BRanC (aroundS wfA plA clA heldA apB heldR held_union leftH mc mc_at rep_of_held call_live behind_addr front_addr)
open Brownfield
open Brownfield.S2BRanE (PR wvc_ran_name)

theorem old_from_new {ilen : X86.Op → Nat} (hlen : ∀ o, 1 ≤ ilen o ∧ ilen o ≤ 15) (nm r : List Nat) (h0 : ∀ b ∈ nm, b ≠ 0 ∧ b < 256) (hr : ∀ b ∈ r, b < 256)
    (hl2 : (nm ++ 0 :: r).length ≤ 2 ^ 20) (Lu : Nat) (hu : 0 < Lu) (hu2 : Lu ≤ 2 ^ 20) (M : Nat) (hM : 0 < M) (hM2 : M ≤ 2 ^ 20)
    {ret0 : W} (hret : X86.canonical ret0 = true) {s : X86.Cpu} (h : Called (nm ++ 0 :: r) Lu ret0 s) :
    ∃ n, ((X86.runP (PR ilen) n s).stopped = false ∧ (X86.runP (PR ilen) n s).rip = ret0 ∧ (X86.runP (PR ilen) n s).regs.get .rsp = 0x200110100000) ∧
      (((enc nm).1.length ≤ Lu ∧ (X86.runP (PR ilen) n s).mem.readN 0x200130000000 8 = 0 ∧
          (X86.runP (PR ilen) n s).mem.readN 0x200120000000 8 = (if (enc nm).2 = true then BitVec.ofNat 64 (enc nm).1.length else 0xFFFFFFFF) ∧
          (∀ i : Nat, i < (enc nm).1.length → (X86.runP (PR ilen) n s).mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 i)) 8 = BitVec.ofNat 64 ((enc nm).1.getD i 0)) ∧
          (∀ i : Nat, (enc nm).1.length ≤ i → i < Lu → (X86.runP (PR ilen) n s).mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 i)) 8 = s.mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 i)) 8) ∧
          ∀ i : Nat, i < (nm ++ 0 :: r).length → (X86.runP (PR ilen) n s).mem.readN (cellAddr 0x200200001000 (BitVec.ofNat 64 i)) 8 = BitVec.ofNat 64 ((nm ++ 0 :: r).getD i 0)) ∨
        (Lu < (enc nm).1.length ∧ (X86.runP (PR ilen) n s).mem.readN 0x200130000000 8 = 1)) ∧
      (∀ i : Nat, i < 512 → (X86.runP (PR ilen) n s).mem.readN (cellAddr 0x200300000000 (BitVec.ofNat 64 i)) 8 = s.mem.readN (cellAddr 0x200300000000 (BitVec.ofNat 64 i)) 8) ∧
      ∀ i : Nat, i < M → (X86.runP (PR ilen) n s).mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 (Lu + i))) 8 = s.mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 (Lu + i))) 8 := by
  obtain ⟨n, hr', hor, hN, hf, hb⟩ := wvc_ran_name hlen nm r h0 hr hl2 Lu hu hu2 M hM hM2 hret h
  refine ⟨n, hr', ?_, hf, hb⟩
  rcases hor with ⟨a, b, c, d, e⟩ | hn
  · exact .inl ⟨a, b, c, d, e, hN⟩
  · exact .inr hn

end Brownfield.R1085

#print axioms Brownfield.R1085.old_from_new
