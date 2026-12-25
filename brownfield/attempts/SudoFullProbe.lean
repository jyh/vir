/-
  row 1098 (PREDICTIONS-SUDO-BUFFER, SB3): the end of `p1c_ran_full` implies that of `p1c_ran`, from the same premises. The statement is `p1c_ran`'s text, put in by a script. And where a text for k arguments is too long, `user_args` is full with the first bytes of that text.
  Nothing imports this file. Predicted: `saltbuild EXIT=0`, both on propext, Classical.choice and Quot.sound at most.
-/
import Brownfield.S2B.RanUcFull

namespace Brownfield.R1098
open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB Brownfield.STU Brownfield.BB
open Brownfield.SU (put vT)
open Brownfield.SP1 (p1Out)
open Brownfield.S2BXC (Held)
open Brownfield.S2BRan (base envLo env0 stkLo rsp0 fr ua Called regF regF_at layFr layUa ffL fuS bsR_ffL wfR plR clR sepR lookFr lookUa callR cpu0 called0)
open Brownfield
open Brownfield.S2BRanC
open Brownfield.UPB (p1Pre p1Pre_of_out)

theorem old_from_new {ilen : X86.Op → Nat} (hlen : ∀ o, 1 ≤ ilen o ∧ ilen o ≤ 15) (size k : Int) (hszR : inRange size = true) (hkR : inRange k = true) (hk : (BitVec.ofInt 64 k).toNat ≠ 0)
    (l : List Nat) (hl : 0 < l.length) (hb : ∀ b ∈ l, b < 256) (hl2 : l.length ≤ 2 ^ 20) (Lu : Nat) (hu : 0 < Lu) (hu2 : Lu ≤ 2 ^ 20) (M : Nat) (hM : 0 < M) (hM2 : M ≤ 2 ^ 20)
    {ret0 : W} (hret : X86.canonical ret0 = true) {s : X86.Cpu} (h : Called l Lu ret0 s) :
    ∃ n, ((X86.runP (PR ilen size k) n s).stopped = false ∧ (X86.runP (PR ilen size k) n s).rip = ret0 ∧ (X86.runP (PR ilen size k) n s).regs.get .rsp = 0x200110100000) ∧
      ((∃ S, p1Out l (BitVec.ofInt 64 k).toNat = some S ∧ S.length ≤ Lu ∧ (X86.runP (PR ilen size k) n s).mem.readN 0x200130000000 8 = 0 ∧
          (X86.runP (PR ilen size k) n s).mem.readN 0x200120000000 8 = 1 ∧ (X86.runP (PR ilen size k) n s).mem.readN 0x200120000008 8 = 0 ∧
          (∀ i : Nat, i < S.length → (X86.runP (PR ilen size k) n s).mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 i)) 8 = BitVec.ofNat 64 ((S.dropLast ++ [0]).getD i 0)) ∧
          ∀ i : Nat, S.length ≤ i → i < Lu → (X86.runP (PR ilen size k) n s).mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 i)) 8 = s.mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 i)) 8) ∨
        ((¬ ∃ S, p1Out l (BitVec.ofInt 64 k).toNat = some S ∧ S.length ≤ Lu) ∧ (X86.runP (PR ilen size k) n s).mem.readN 0x200130000000 8 = 1)) ∧
      (∀ i : Nat, i < l.length → (X86.runP (PR ilen size k) n s).mem.readN (cellAddr 0x200200001000 (BitVec.ofNat 64 i)) 8 = BitVec.ofNat 64 (l.getD i 0)) ∧
      (∀ i : Nat, i < 512 → (X86.runP (PR ilen size k) n s).mem.readN (cellAddr 0x200300000000 (BitVec.ofNat 64 i)) 8 = s.mem.readN (cellAddr 0x200300000000 (BitVec.ofNat 64 i)) 8) ∧
      ∀ i : Nat, i < M → (X86.runP (PR ilen size k) n s).mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 (Lu + i))) 8 = s.mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 (Lu + i))) 8 := by
  obtain ⟨n, hr, hor, hN, hf, hB⟩ := p1c_ran_full hlen size k hszR hkR hk l hl hb hl2 Lu hu hu2 M hM hM2 hret h
  refine ⟨n, hr, ?_, hN, hf, hB⟩
  rcases hor with hn | ⟨a, b, -⟩
  · exact .inl hn
  · exact .inr ⟨a, b⟩

/-- A text that is too long: FAULT, and each cell of `user_args` holds the byte that the text has in its place. -/
theorem too_long {ilen : X86.Op → Nat} (hlen : ∀ o, 1 ≤ ilen o ∧ ilen o ≤ 15) (size k : Int) (hszR : inRange size = true) (hkR : inRange k = true) (hk : (BitVec.ofInt 64 k).toNat ≠ 0)
    (l : List Nat) (hl : 0 < l.length) (hb : ∀ b ∈ l, b < 256) (hl2 : l.length ≤ 2 ^ 20) (Lu : Nat) (hu : 0 < Lu) (hu2 : Lu ≤ 2 ^ 20)
    {ret0 : W} (hret : X86.canonical ret0 = true) {s : X86.Cpu} (h : Called l Lu ret0 s) {S : List Nat} (hS : p1Out l (BitVec.ofInt 64 k).toNat = some S) (hL : Lu < S.length) :
    ∃ n, (X86.runP (PR ilen size k) n s).rip = ret0 ∧ (X86.runP (PR ilen size k) n s).mem.readN 0x200130000000 8 = 1 ∧
      ∀ i : Nat, i < Lu → (X86.runP (PR ilen size k) n s).mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 i)) 8 = BitVec.ofNat 64 (S.getD i 0) := by
  obtain ⟨n, ⟨-, h2, -⟩, hor, -, -, -⟩ := p1c_ran_full hlen size k hszR hkR hk l hl hb hl2 Lu hu hu2 1 (by decide) (by decide) hret h
  rw [p1Pre_of_out _ _ _ hS] at hor
  rcases hor with ⟨S', hS', hL', -⟩ | ⟨-, h4, hu⟩
  · rw [hS] at hS'
    rw [← Option.some.inj hS'] at hL'
    exact absurd hL (by omega)
  · exact ⟨n, h2, h4, fun i hi => (hu i hi).trans (if_pos (by omega))⟩

end Brownfield.R1098

#print axioms Brownfield.R1098.old_from_new
#print axioms Brownfield.R1098.too_long
