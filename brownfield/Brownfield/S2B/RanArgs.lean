/-
  row 1076 (the non-author read of rows 1074 and 1075): THE FIXED LOOP OF sudo 1.9.5p2, COMPILED AND CALLED ON PACKED ARGUMENTS WITH THE SIZE THAT SUDO'S CALLER COMPUTES, at the addresses where s4/ ran it. `p2_ran` speaks of one pass over the bytes of `from` (`p2Out`) and of a domain (`Safe`); here are neither.
  The arguments are lists of bytes without a NUL. `from` holds each of them with a NUL behind it, and then anything; k is how many there are; `size` is at least the bytes that they take with their NULs, which is what sudo's caller computes, and at most the cells of `user_args`.
  It is not sudo's own call: sudo hands its loop one pointer for each argument, and here the arguments lie one behind the other in one buffer (s4/RESULTS-S4-SUDO.md, Limits).
  - Part 1: the two texts, `packed` and `spaced`, and what one pass gives for them. Part 2: the premises of `p2_ran`, all at once. Part 3: `p2_ran_args`, the plain program, and `p2j_ran_args`, the hardened one. Part 4: a closed call.
-/
import Brownfield.S2B.RanUj

namespace Brownfield.S2BArgs
open VIRC VIRL1 VIRL2
open Brownfield.SU (unesc)
open Brownfield.SP2 (p2Out p2Out_zero arg_text unesc_length Safe)
open Brownfield.S2BRan (Called cpu0 called0)
open Brownfield.S2BRanV (written)
open Brownfield

/-! ## 1. The arguments in `from`, and the text that they should give -/

/-- Each argument with a NUL behind it, one behind the other: what lies in `from`. -/
def packed : List (List Nat) → List Nat
  | [] => []
  | a :: as => a ++ 0 :: packed as

/-- Each argument without its escapes (`unesc`: a backslash goes, the byte behind it stays, unless that is a space or there is none) and a space behind it. -/
def spaced : List (List Nat) → List Nat
  | [] => []
  | a :: as => unesc a ++ 32 :: spaced as

/-- One pass over the packed arguments gives that text and comes to their end, whatever lies behind them, and whether or not an argument ends in a backslash. -/
theorem pass_packed : ∀ (as : List (List Nat)), (∀ a ∈ as, ∀ b ∈ a, b ≠ 0) → ∀ (r : List Nat), p2Out (packed as ++ r) as.length = (spaced as, true)
  | [], _, r => p2Out_zero r
  | a :: as, h, r => by
    have i := pass_packed as (fun x hx => h x (List.mem_cons_of_mem _ hx)) r
    show p2Out ((a ++ 0 :: packed as) ++ r) (as.length + 1) = _
    rw [List.append_assoc, List.cons_append, arg_text a (h a List.mem_cons_self), i]
    first | done | rfl

/-- There is a byte at least for each argument. -/
theorem spaced_pos : ∀ (as : List (List Nat)), as.length ≤ (spaced as).length
  | [] => Nat.le_refl 0
  | a :: as => by
    have i := spaced_pos as
    show as.length + 1 ≤ (unesc a ++ 32 :: spaced as).length
    rw [List.length_append, List.length_cons]
    omega

/-- The text takes no more than the arguments with their NULs. -/
theorem spaced_le : ∀ (as : List (List Nat)), (spaced as).length ≤ (packed as).length
  | [] => Nat.le_refl 0
  | a :: as => by
    have i := spaced_le as
    have j := unesc_length a
    show (unesc a ++ 32 :: spaced as).length ≤ (a ++ 0 :: packed as).length
    rw [List.length_append, List.length_append, List.length_cons, List.length_cons]
    omega

/-- The bytes of the packed arguments. -/
theorem packed_byte : ∀ (as : List (List Nat)), (∀ a ∈ as, ∀ b ∈ a, b < 256) → ∀ b ∈ packed as, b < 256
  | [], _, b, hb => absurd hb List.not_mem_nil
  | a :: as, h, b, hb => by
    have hb' : b ∈ a ++ 0 :: packed as := hb
    rcases List.mem_append.1 hb' with h1 | h1
    · exact h a List.mem_cons_self b h1
    · rcases List.mem_cons.1 h1 with h2 | h2
      · rw [h2]; decide
      · exact packed_byte as (fun x hx => h x (List.mem_cons_of_mem _ hx)) b h2

/-! ## 2. The premises of `p2_ran` -/

/-- A number that is small is itself as a word. -/
theorem word_nat {n : Nat} (h : n ≤ 2 ^ 20) : (BitVec.ofInt 64 (n : Int)).toNat = n := by
  rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

theorem nat_inRange {n : Nat} (h : n ≤ 2 ^ 20) : inRange (n : Int) = true := by
  rw [inRange, decide_eq_true_eq]
  omega

section
variable {as : List (List Nat)} (hne : as ≠ []) (h0 : ∀ a ∈ as, ∀ b ∈ a, b ≠ 0 ∧ b < 256) {r : List Nat} (hr : ∀ b ∈ r, b < 256) (hl : (packed as ++ r).length ≤ 2 ^ 20)
  {size Lu : Nat} (hs : (packed as).length ≤ size) (hsu : size ≤ Lu) (hu : Lu ≤ 2 ^ 20)

include hne in
theorem count_pos : 0 < as.length := List.length_pos_iff.2 hne

include hl in
theorem count_small : as.length ≤ 2 ^ 20 := by
  have h1 := spaced_pos as
  have h2 := spaced_le as
  rw [List.length_append] at hl
  omega

include hne hl in
theorem count_word : (BitVec.ofInt 64 (as.length : Int)).toNat ≠ 0 := by
  rw [word_nat (count_small hl)]
  have := count_pos hne
  omega

include h0 hr in
theorem from_byte : ∀ b ∈ packed as ++ r, b < 256 := by
  intro b hb
  rcases List.mem_append.1 hb with h | h
  · exact packed_byte as (fun a ha x hx => (h0 a ha x hx).2) b h
  · exact hr b h

include h0 hl in
theorem from_pass : p2Out (packed as ++ r) (BitVec.ofInt 64 (as.length : Int)).toNat = (spaced as, true) := by
  rw [word_nat (count_small hl)]
  exact pass_packed as (fun a ha x hx => (h0 a ha x hx).1) r

include hs hsu in
theorem from_safe : Safe (spaced as) true (BitVec.ofInt 64 (size : Int)).toNat Lu := by
  have := spaced_le as
  exact .inl ⟨rfl, by omega⟩

include hs hsu hu in
theorem from_fits : true = true ∧ (spaced as).length ≤ (BitVec.ofInt 64 (size : Int)).toNat := by
  have := spaced_le as
  rw [word_nat (n := size) (by omega)]
  exact ⟨rfl, by omega⟩

include hs hsu hu in
theorem from_written : written (spaced as) true (BitVec.ofInt 64 (size : Int)).toNat = (spaced as).dropLast ++ [0] := by
  unfold written
  rw [if_pos (from_fits hs hsu hu)]

include hne in
theorem ended_length : ((spaced as).dropLast ++ [0]).length = (spaced as).length := by
  have h1 := spaced_pos as
  have h2 := count_pos hne
  rw [List.length_append, List.length_dropLast, List.length_singleton]
  omega

end

/-! ## 3. The two programs -/

/-- **THE COMPILED FIX ON PACKED ARGUMENTS, WITH THE SIZE THAT SUDO'S CALLER COMPUTES OR A LARGER ONE.** `as` is any list of arguments but the empty one, each a list of bytes without a NUL; `from` holds them packed, with any bytes r behind them; k is their number; `size` is at least the bytes that they take and at most the cells of `user_args`.
The plain program comes back to its caller with the status of a normal return and the answer 1, 0 (`user_args`, at offset 0). In `user_args` stand the arguments without their escapes, a space between each two, and a NUL at the end; the cells behind that are as they were, and `from` is as it was. An argument that ends in a backslash is no exception. -/
theorem p2_ran_args {ilen : X86.Op → Nat} (hlen : ∀ o, 1 ≤ ilen o ∧ ilen o ≤ 15) (as : List (List Nat)) (hne : as ≠ []) (h0 : ∀ a ∈ as, ∀ b ∈ a, b ≠ 0 ∧ b < 256)
    (r : List Nat) (hr : ∀ b ∈ r, b < 256) (hl : (packed as ++ r).length ≤ 2 ^ 20) (size Lu : Nat) (hs : (packed as).length ≤ size) (hsu : size ≤ Lu) (hu : Lu ≤ 2 ^ 20)
    {ret0 : W} (hret : X86.canonical ret0 = true) {s : X86.Cpu} (h : Called (packed as ++ r) Lu ret0 s) :
    ∃ n, (X86.runP (S2BRanV.PR ilen size as.length) n s).stopped = false ∧ (X86.runP (S2BRanV.PR ilen size as.length) n s).rip = ret0 ∧
      (X86.runP (S2BRanV.PR ilen size as.length) n s).regs.get .rsp = 0x200110100000 ∧
      (X86.runP (S2BRanV.PR ilen size as.length) n s).mem.readN 0x200130000000 8 = 0 ∧
      (X86.runP (S2BRanV.PR ilen size as.length) n s).mem.readN 0x200120000000 8 = 1 ∧ (X86.runP (S2BRanV.PR ilen size as.length) n s).mem.readN 0x200120000008 8 = 0 ∧
      (∀ i : Nat, i < (spaced as).length →
        (X86.runP (S2BRanV.PR ilen size as.length) n s).mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 i)) 8 = BitVec.ofNat 64 (((spaced as).dropLast ++ [0]).getD i 0)) ∧
      (∀ i : Nat, (spaced as).length ≤ i → i < Lu →
        (X86.runP (S2BRanV.PR ilen size as.length) n s).mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 i)) 8 = s.mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 i)) 8) ∧
      ∀ i : Nat, i < (packed as ++ r).length → (X86.runP (S2BRanV.PR ilen size as.length) n s).mem.readN (cellAddr 0x200200001000 (BitVec.ofNat 64 i)) 8 = BitVec.ofNat 64 ((packed as ++ r).getD i 0) := by
  have hp := spaced_pos as
  have hq := spaced_le as
  have hc := count_pos hne
  obtain ⟨n, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := S2BRanV.p2_ran hlen size as.length (nat_inRange (by omega)) (nat_inRange (count_small hl)) (count_word hne hl) (packed as ++ r) (from_byte h0 hr) hl Lu (by omega) hu
    (spaced as) true (from_pass h0 hl) (from_safe hs hsu) hret h
  rw [if_pos (from_fits hs hsu hu)] at h5
  rw [from_written hs hsu hu, ended_length hne] at h7 h8
  exact ⟨n, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-- **And the hardened program.** The same premises and the same end. -/
theorem p2j_ran_args {ilen : X86.Op → Nat} (hlen : ∀ o, 1 ≤ ilen o ∧ ilen o ≤ 15) (as : List (List Nat)) (hne : as ≠ []) (h0 : ∀ a ∈ as, ∀ b ∈ a, b ≠ 0 ∧ b < 256)
    (r : List Nat) (hr : ∀ b ∈ r, b < 256) (hl : (packed as ++ r).length ≤ 2 ^ 20) (size Lu : Nat) (hs : (packed as).length ≤ size) (hsu : size ≤ Lu) (hu : Lu ≤ 2 ^ 20)
    {ret0 : W} (hret : X86.canonical ret0 = true) {s : X86.Cpu} (h : Called (packed as ++ r) Lu ret0 s) :
    ∃ n, (X86.runP (S2BRanVJ.PR ilen size as.length) n s).stopped = false ∧ (X86.runP (S2BRanVJ.PR ilen size as.length) n s).rip = ret0 ∧
      (X86.runP (S2BRanVJ.PR ilen size as.length) n s).regs.get .rsp = 0x200110100000 ∧
      (X86.runP (S2BRanVJ.PR ilen size as.length) n s).mem.readN 0x200130000000 8 = 0 ∧
      (X86.runP (S2BRanVJ.PR ilen size as.length) n s).mem.readN 0x200120000000 8 = 1 ∧ (X86.runP (S2BRanVJ.PR ilen size as.length) n s).mem.readN 0x200120000008 8 = 0 ∧
      (∀ i : Nat, i < (spaced as).length →
        (X86.runP (S2BRanVJ.PR ilen size as.length) n s).mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 i)) 8 = BitVec.ofNat 64 (((spaced as).dropLast ++ [0]).getD i 0)) ∧
      (∀ i : Nat, (spaced as).length ≤ i → i < Lu →
        (X86.runP (S2BRanVJ.PR ilen size as.length) n s).mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 i)) 8 = s.mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 i)) 8) ∧
      ∀ i : Nat, i < (packed as ++ r).length → (X86.runP (S2BRanVJ.PR ilen size as.length) n s).mem.readN (cellAddr 0x200200001000 (BitVec.ofNat 64 i)) 8 = BitVec.ofNat 64 ((packed as ++ r).getD i 0) := by
  have hp := spaced_pos as
  have hq := spaced_le as
  have hc := count_pos hne
  obtain ⟨n, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := S2BRanVJ.p2j_ran hlen size as.length (nat_inRange (by omega)) (nat_inRange (count_small hl)) (count_word hne hl) (packed as ++ r) (from_byte h0 hr) hl Lu (by omega) hu
    (spaced as) true (from_pass h0 hl) (from_safe hs hsu) hret h
  rw [if_pos (from_fits hs hsu hu)] at h5
  rw [from_written hs hsu hu, ended_length hne] at h7 h8
  exact ⟨n, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

/-! ## 4. A closed call -/

/-- The two arguments `\` and `a`, the first a lone backslash, on `p1_ran_closed`'s machine, with the caller's `size`, 4: `user_args` holds `\`, a space, `a` and a NUL. -/
theorem p2j_args_closed : ∃ n, (X86.runP (S2BRanVJ.PR S2BRan.S4.ilen 4 2) n cpu0).rip = 0x500000 ∧ (X86.runP (S2BRanVJ.PR S2BRan.S4.ilen 4 2) n cpu0).mem.readN 0x200120000000 8 = 1 ∧
    (X86.runP (S2BRanVJ.PR S2BRan.S4.ilen 4 2) n cpu0).mem.readN 0x200300001000 8 = 92 ∧ (X86.runP (S2BRanVJ.PR S2BRan.S4.ilen 4 2) n cpu0).mem.readN 0x200300001008 8 = 32 ∧
    (X86.runP (S2BRanVJ.PR S2BRan.S4.ilen 4 2) n cpu0).mem.readN 0x200300001010 8 = 97 ∧ (X86.runP (S2BRanVJ.PR S2BRan.S4.ilen 4 2) n cpu0).mem.readN 0x200300001018 8 = 0 := by
  obtain ⟨n, -, h2, -, -, h5, -, hc, -, -⟩ := p2j_ran_args S2BRan.S4.ilen_ok [[92], [97]] (by decide) (by decide) [] (by decide) (by decide) 4 4 (by decide) (by decide) (by decide) (by decide) called0
  exact ⟨n, h2, h5, hc 0 (by decide), hc 1 (by decide), hc 2 (by decide), hc 3 (by decide)⟩

end Brownfield.S2BArgs

#print axioms Brownfield.S2BArgs.pass_packed
#print axioms Brownfield.S2BArgs.p2_ran_args
#print axioms Brownfield.S2BArgs.p2j_ran_args
#print axioms Brownfield.S2BArgs.p2j_args_closed
