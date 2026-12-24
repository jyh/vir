/-
  row 1084 (PREDICTIONS-SUDO-P1-ARGS): THE LOOP OF CVE-2021-3156, COMPILED WITH BOUNDS CHECKS, CALLED ON PACKED ARGUMENTS, at the addresses where s4/ ran it. `p1c_ran` (RanUc.lean) speaks of one pass over the bytes of `from`; here are the arguments, as in RanArgs.lean for the fixed loop.
  An argument is HIT if it ends in a backslash that no other backslash escapes (`hitsBug`).
  - Part 1: one pass over packed arguments. None is hit: the right text (`pass1_clean`). One is hit: no text, or one with a NUL where the right one has the backslash (`pass1_hit`).
  - Part 2: `p1c_ran_args`: which of the two it is, at the machine. Part 3: a closed call.
  What it does NOT say: when a hit ends in FAULT and when in a wrong text. That hangs on what lies behind the arguments.
-/
import Brownfield.S2B.RanUc
import Brownfield.S2B.RanArgs

namespace Brownfield.S2BArgsC
open VIRC VIRL1 VIRL2
open Brownfield.SU (unesc)
open Brownfield.SP1 (p1Out p1Out_zero p1Out_count arg_clean arg_hit hitsBug map_some dropLast_mid)
open Brownfield.S2BRan (Called cpu0 called0)
open Brownfield.S2BRanC (PR p1c_ran)
open Brownfield.S2BArgs (packed spaced spaced_pos spaced_le packed_byte word_nat nat_inRange count_small count_word ended_length)
open Brownfield

/-! ## 1. One pass over the packed arguments -/

/-- No argument is hit: the right text, whatever lies behind them. -/
theorem pass1_clean : ∀ (as : List (List Nat)), (∀ a ∈ as, ∀ b ∈ a, b ≠ 0) → (∀ a ∈ as, hitsBug a = false) → ∀ (r : List Nat),
    p1Out (packed as ++ r) as.length = some (spaced as)
  | [], _, _, r => p1Out_zero r
  | a :: as, h, hc, r => by
    have i := pass1_clean as (fun x hx => h x (List.mem_cons_of_mem _ hx)) (fun x hx => hc x (List.mem_cons_of_mem _ hx)) r
    show p1Out ((a ++ 0 :: packed as) ++ r) (as.length + 1) = _
    rw [List.append_assoc, List.cons_append, arg_clean a (h a List.mem_cons_self) (hc a List.mem_cons_self), i]
    first | done | rfl

/-- **One argument is hit, and a text comes out all the same:** it has a NUL where the right one has the backslash, and both go on behind it. -/
theorem pass1_hit : ∀ (as : List (List Nat)), (∀ a ∈ as, ∀ b ∈ a, b ≠ 0) → (∃ a ∈ as, hitsBug a = true) → ∀ (r S : List Nat),
    p1Out (packed as ++ r) as.length = some S → ∃ u x y, S = u ++ 0 :: x ∧ spaced as = u ++ 92 :: y ∧ x ≠ [] ∧ y ≠ []
  | [], _, hh, _, _, _ => by
    obtain ⟨a, ha, -⟩ := hh
    exact absurd ha List.not_mem_nil
  | a :: as, h0, hh, r, S, hp => by
    have hp' : p1Out ((a ++ 0 :: packed as) ++ r) (as.length + 1) = some S := hp
    rw [List.append_assoc, List.cons_append] at hp'
    cases hb : hitsBug a with
    | true =>
      obtain ⟨u, hu, h⟩ := arg_hit a (h0 a List.mem_cons_self) hb
      rw [h] at hp'
      obtain ⟨s, hs', rfl⟩ := map_some hp'
      refine ⟨u, s, 32 :: spaced as, rfl, ?_, ?_, List.cons_ne_nil _ _⟩
      · show unesc a ++ (32 :: spaced as) = _
        rw [hu, List.append_assoc, List.singleton_append]
      · rintro rfl
        have i := (p1Out_count _ _ _ hs').2
        simp at i
    | false =>
      rw [arg_clean a (h0 a List.mem_cons_self) hb] at hp'
      obtain ⟨s, hs', rfl⟩ := map_some hp'
      have hh' : ∃ a' ∈ as, hitsBug a' = true := by
        obtain ⟨x, hx, hxb⟩ := hh
        rcases List.mem_cons.1 hx with e | hx
        · rw [e, hb] at hxb
          cases hxb
        · exact ⟨x, hx, hxb⟩
      obtain ⟨u, x, y, rfl, h2, hx, hy⟩ := pass1_hit as (fun x hx => h0 x (List.mem_cons_of_mem _ hx)) hh' r s hs'
      refine ⟨unesc a ++ 32 :: u, x, y, ?_, ?_, hx, hy⟩
      · simp
      · show unesc a ++ (32 :: spaced as) = _
        rw [h2]
        simp

/-- The cell of a text where it goes on with v. -/
theorem getD_mid (u w : List Nat) (v : Nat) : (u ++ v :: w).getD u.length 0 = v := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  first | done | rfl

/-! ## 2. The machine -/

/-- **`p1c_ran_args`: THE LOOP OF CVE-2021-3156 WITH BOUNDS CHECKS, ON ANY ARGUMENTS.** as is any list of arguments but the empty one, bytes without a NUL; `from` holds them packed, and anything behind them, 2^20 cells at most; k is how many there are; `user_args` has room for the arguments with their NULs, which is what sudo's caller computes; `size` is any number, the old loop does not use it. The machine comes back to its caller, and:
- no argument ends in an unescaped backslash, the status is that of a normal return, and `user_args` holds the right text; or
- one does, and the status is FAULT, or it is normal and at some place `user_args` has a NUL where the right text has the backslash.
In every case `from`, the 512 cells in front of `user_args` and the M cells behind it are as they were. -/
theorem p1c_ran_args {ilen : X86.Op → Nat} (hlen : ∀ o, 1 ≤ ilen o ∧ ilen o ≤ 15) (as : List (List Nat)) (hne : as ≠ []) (h0 : ∀ a ∈ as, ∀ b ∈ a, b ≠ 0 ∧ b < 256)
    (r : List Nat) (hr : ∀ b ∈ r, b < 256) (hl : (packed as ++ r).length ≤ 2 ^ 20) (size : Int) (hszR : inRange size = true) (Lu : Nat) (hs : (packed as).length ≤ Lu) (hu : Lu ≤ 2 ^ 20)
    (M : Nat) (hM : 0 < M) (hM2 : M ≤ 2 ^ 20) {ret0 : W} (hret : X86.canonical ret0 = true) {s : X86.Cpu} (h : Called (packed as ++ r) Lu ret0 s) :
    ∃ n, ((X86.runP (PR ilen size as.length) n s).stopped = false ∧ (X86.runP (PR ilen size as.length) n s).rip = ret0 ∧ (X86.runP (PR ilen size as.length) n s).regs.get .rsp = 0x200110100000) ∧
      (((∀ a ∈ as, hitsBug a = false) ∧ (X86.runP (PR ilen size as.length) n s).mem.readN 0x200130000000 8 = 0 ∧
          (X86.runP (PR ilen size as.length) n s).mem.readN 0x200120000000 8 = 1 ∧ (X86.runP (PR ilen size as.length) n s).mem.readN 0x200120000008 8 = 0 ∧
          (∀ i : Nat, i < (spaced as).length →
            (X86.runP (PR ilen size as.length) n s).mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 i)) 8 = BitVec.ofNat 64 (((spaced as).dropLast ++ [0]).getD i 0)) ∧
          ∀ i : Nat, (spaced as).length ≤ i → i < Lu →
            (X86.runP (PR ilen size as.length) n s).mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 i)) 8 = s.mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 i)) 8) ∨
        ((∃ a ∈ as, hitsBug a = true) ∧
          ((X86.runP (PR ilen size as.length) n s).mem.readN 0x200130000000 8 = 1 ∨
            ((X86.runP (PR ilen size as.length) n s).mem.readN 0x200130000000 8 = 0 ∧
              ∃ i : Nat, i < Lu ∧ i < (spaced as).length ∧ ((spaced as).dropLast ++ [0]).getD i 0 = 92 ∧
                (X86.runP (PR ilen size as.length) n s).mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 i)) 8 = 0)))) ∧
      (∀ i : Nat, i < (packed as ++ r).length → (X86.runP (PR ilen size as.length) n s).mem.readN (cellAddr 0x200200001000 (BitVec.ofNat 64 i)) 8 = BitVec.ofNat 64 ((packed as ++ r).getD i 0)) ∧
      (∀ i : Nat, i < 512 → (X86.runP (PR ilen size as.length) n s).mem.readN (cellAddr 0x200300000000 (BitVec.ofNat 64 i)) 8 = s.mem.readN (cellAddr 0x200300000000 (BitVec.ofNat 64 i)) 8) ∧
      ∀ i : Nat, i < M → (X86.runP (PR ilen size as.length) n s).mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 (Lu + i))) 8 = s.mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 (Lu + i))) 8 := by
  have hp := spaced_pos as
  have hq := spaced_le as
  have hc : 0 < as.length := List.length_pos_iff.2 hne
  have hb : ∀ b ∈ packed as ++ r, b < 256 := by
    intro b hb
    rcases List.mem_append.1 hb with h1 | h1
    · exact packed_byte as (fun a ha x hx => (h0 a ha x hx).2) b h1
    · exact hr b h1
  have h0' : ∀ a ∈ as, ∀ b ∈ a, b ≠ 0 := fun a ha b hb => (h0 a ha b hb).1
  have hl0 : 0 < (packed as ++ r).length := by
    rw [List.length_append]
    omega
  obtain ⟨n, hret', hor, hF, hA, hB⟩ := p1c_ran hlen size as.length hszR (nat_inRange (count_small hl)) (count_word hne hl) (packed as ++ r) hl0 hb hl Lu (by omega) hu M hM hM2 hret h
  rw [word_nat (count_small hl)] at hor
  refine ⟨n, hret', ?_, hF, hA, hB⟩
  by_cases hh : ∃ a ∈ as, hitsBug a = true
  · refine .inr ⟨hh, ?_⟩
    rcases hor with ⟨S, hS, hSL, h4, -, -, hcell, -⟩ | ⟨-, h4⟩
    · obtain ⟨u, x, y, rfl, h2, hx, hy⟩ := pass1_hit as h0' hh r S hS
      have hu1 : u.length < (u ++ 0 :: x).length := by
        rw [List.length_append, List.length_cons]
        omega
      refine .inr ⟨h4, u.length, by omega, ?_, ?_, ?_⟩
      · rw [h2, List.length_append, List.length_cons]
        omega
      · rw [h2, dropLast_mid u 92 hy]
        exact getD_mid _ _ _
      · rw [hcell u.length hu1, dropLast_mid u 0 hx, getD_mid]
        first | done | rfl
    · exact .inl h4
  · have hcl : ∀ a ∈ as, hitsBug a = false := by
      intro a ha
      cases hx : hitsBug a with
      | false => rfl
      | true => exact absurd ⟨a, ha, hx⟩ hh
    have e := pass1_clean as h0' hcl r
    refine .inl ⟨hcl, ?_⟩
    rcases hor with ⟨S, hS, -, h4, h5, h6, hcell, hrest⟩ | ⟨hn, -⟩
    · obtain rfl : spaced as = S := Option.some.inj (e.symm.trans hS)
      exact ⟨h4, h5, h6, hcell, hrest⟩
    · exact absurd ⟨spaced as, e, by omega⟩ hn

/-! ## 3. A closed call -/

/-- The two arguments `\` and `a` on `p1c_closed_fault`'s machine, `user_args` of four cells, the caller's room. The first argument is hit: the status is FAULT, or a NUL stands at a place where the right text, `\`, space, `a`, NUL, has the backslash. No premise is left. (Which of the two it is `p1c_closed_fault` says: FAULT.) -/
theorem p1c_args_closed : ∃ n, (X86.runP (PR S2BRan.S4.ilen 4 2) n cpu0).rip = 0x500000 ∧
    ((X86.runP (PR S2BRan.S4.ilen 4 2) n cpu0).mem.readN 0x200130000000 8 = 1 ∨
      ((X86.runP (PR S2BRan.S4.ilen 4 2) n cpu0).mem.readN 0x200130000000 8 = 0 ∧
        ∃ i : Nat, i < 4 ∧ i < (spaced [[92], [97]]).length ∧ ((spaced [[92], [97]]).dropLast ++ [0]).getD i 0 = 92 ∧
          (X86.runP (PR S2BRan.S4.ilen 4 2) n cpu0).mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 i)) 8 = 0)) := by
  obtain ⟨n, ⟨-, h2, -⟩, hor, -, -, -⟩ := p1c_ran_args S2BRan.S4.ilen_ok [[92], [97]] (by decide) (by decide) [] (by decide) (by decide) 4 (by decide) 4 (by decide) (by decide) 1 (by decide) (by decide) (by decide) called0
  rcases hor with ⟨hc, -⟩ | ⟨-, h⟩
  · exact absurd (hc [92] (by decide)) (by decide)
  · exact ⟨n, h2, h⟩

end Brownfield.S2BArgsC

#print axioms Brownfield.S2BArgsC.pass1_clean
#print axioms Brownfield.S2BArgsC.pass1_hit
#print axioms Brownfield.S2BArgsC.p1c_ran_args
#print axioms Brownfield.S2BArgsC.p1c_args_closed
