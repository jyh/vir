/-
  row 1100 (PREDICTIONS-SUDO-BUFFER, addendum 2): HOW FAR A CALLER MAY TRUST `user_args` WHEN THE CHECKED LOOP OF CVE-2021-3156 WAS CALLED ON PACKED ARGUMENTS AND ONE OF THEM IS HIT. `p1c_ran_args` (RanArgsUc.lean) says FAULT, or somewhere a NUL for a backslash. Here: at either end `user_args` holds the right text up to a place, and in that place a NUL where the right text has the backslash.
  - Part 1: what the loop writes for one argument, and for packed arguments of which one is hit (`p1Pre`; twins of `arg_clean`, `arg_hit` and `pass1_hit`, which speak of `p1Out`, and so only of a loop that comes to its end).
  - Part 2: `p1c_ran_args_full`, from `p1c_ran_full`: nothing new of the machine. Part 3: a closed call.
  What it does NOT say: what `user_args` holds behind that place (`p1c_ran_full` has it, as `p1Pre`), or when a hit ends in FAULT and when in a normal return.
-/
import Brownfield.S2B.RanUcFull
import Brownfield.S2B.RanArgsUc

namespace Brownfield.S2BArgsF
open VIRC VIRL1 VIRL2
open Brownfield.SU (unesc isSp unesc_keep unesc_sp unesc_esc)
open Brownfield.SP1 (p1Out hitsBug hitsBug_keep hitsBug_sp hitsBug_esc dropLast_mid)
open Brownfield.UPB (p1Pre p1Pre_nul p1Pre_keep p1Pre_sp p1Pre_esc p1Pre_of_out)
open Brownfield.S2BRan (Called)
open Brownfield.S2BRanC (PR p1c_ran_full)
open Brownfield.S2BArgs (packed spaced spaced_pos spaced_le packed_byte word_nat nat_inRange count_small count_word)
open Brownfield.S2BArgsC (pass1_clean getD_mid)
open Brownfield

/-! ## 1. What the loop writes for packed arguments -/

/-- An argument that is not hit: its unescape and a space, and then what the loop writes for the rest. -/
theorem pre_clean : ∀ (a : List Nat), (∀ b ∈ a, b ≠ 0) → hitsBug a = false → ∀ (r : List Nat) (k : Nat),
    p1Pre (a ++ 0 :: r) (k + 1) = unesc a ++ 32 :: p1Pre r k
  | [], _, _, r, k => p1Pre_nul r k
  | [b], h0, hh, r, k => by
    have hb0 : b ≠ 0 := h0 b (by simp)
    have hb : b ≠ 92 := by rintro rfl; exact absurd hh (by decide)
    show p1Pre (b :: 0 :: r) (k + 1) = _
    rw [p1Pre_keep hb0 hb, p1Pre_nul]
    first | done | rfl
  | b :: c :: a, h0, hh, r, k => by
    have hb0 : b ≠ 0 := h0 b (by simp)
    by_cases hb : b = 92
    · subst hb
      cases hs : isSp c with
      | true =>
        rw [hitsBug_sp hs] at hh
        have ih := pre_clean (c :: a) (fun x hx => h0 x (List.mem_cons_of_mem _ hx)) hh r k
        show p1Pre (92 :: c :: (a ++ 0 :: r)) (k + 1) = _
        rw [p1Pre_sp hs, show c :: (a ++ 0 :: r) = (c :: a) ++ 0 :: r from rfl, ih, unesc_sp hs]
        first | done | rfl
      | false =>
        rw [hitsBug_esc hs] at hh
        have ih := pre_clean a (fun x hx => h0 x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))) hh r k
        show p1Pre (92 :: c :: (a ++ 0 :: r)) (k + 1) = _
        rw [p1Pre_esc hs, ih, unesc_esc hs]
        first | done | rfl
    · rw [hitsBug_keep hb] at hh
      have ih := pre_clean (c :: a) (fun x hx => h0 x (List.mem_cons_of_mem _ hx)) hh r k
      show p1Pre (b :: ((c :: a) ++ 0 :: r)) (k + 1) = _
      rw [p1Pre_keep hb0 hb, ih, unesc_keep hb]
      first | done | rfl

/-- An argument that is hit: where its unescape ends in the backslash, the loop writes the NUL. -/
theorem pre_hit : ∀ (a : List Nat), (∀ b ∈ a, b ≠ 0) → hitsBug a = true → ∃ u, unesc a = u ++ [92] ∧
    ∀ (r : List Nat) (k : Nat), p1Pre (a ++ 0 :: r) (k + 1) = u ++ 0 :: p1Pre r (k + 1)
  | [], _, hh => absurd hh (by decide)
  | [b], _, hh => by
    have hb : b = 92 := by simpa [hitsBug] using hh
    subst hb
    refine ⟨[], rfl, fun r k => ?_⟩
    show p1Pre (92 :: 0 :: r) (k + 1) = _
    rw [p1Pre_esc (by decide)]
    first | done | rfl
  | b :: c :: a, h0, hh => by
    have hb0 : b ≠ 0 := h0 b (by simp)
    by_cases hb : b = 92
    · subst hb
      cases hs : isSp c with
      | true =>
        rw [hitsBug_sp hs] at hh
        obtain ⟨u, hu, ih⟩ := pre_hit (c :: a) (fun x hx => h0 x (List.mem_cons_of_mem _ hx)) hh
        refine ⟨92 :: u, by rw [unesc_sp hs, hu, List.cons_append], fun r k => ?_⟩
        show p1Pre (92 :: c :: (a ++ 0 :: r)) (k + 1) = _
        rw [p1Pre_sp hs, show c :: (a ++ 0 :: r) = (c :: a) ++ 0 :: r from rfl, ih]
        first | done | rfl
      | false =>
        rw [hitsBug_esc hs] at hh
        obtain ⟨u, hu, ih⟩ := pre_hit a (fun x hx => h0 x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))) hh
        refine ⟨c :: u, by rw [unesc_esc hs, hu, List.cons_append], fun r k => ?_⟩
        show p1Pre (92 :: c :: (a ++ 0 :: r)) (k + 1) = _
        rw [p1Pre_esc hs, ih]
        first | done | rfl
    · rw [hitsBug_keep hb] at hh
      obtain ⟨u, hu, ih⟩ := pre_hit (c :: a) (fun x hx => h0 x (List.mem_cons_of_mem _ hx)) hh
      refine ⟨b :: u, by rw [unesc_keep hb, hu, List.cons_append], fun r k => ?_⟩
      show p1Pre (b :: ((c :: a) ++ 0 :: r)) (k + 1) = _
      rw [p1Pre_keep hb0 hb, ih]
      first | done | rfl

/-- **One argument is hit:** what the loop writes and the right text go together up to a place, and there the one has a NUL and the other the backslash. Whether the loop comes to an end does not matter. -/
theorem pass_pre_hit : ∀ (as : List (List Nat)), (∀ a ∈ as, ∀ b ∈ a, b ≠ 0) → (∃ a ∈ as, hitsBug a = true) → ∀ (r : List Nat),
    ∃ u x y, p1Pre (packed as ++ r) as.length = u ++ 0 :: x ∧ spaced as = u ++ 92 :: y ∧ y ≠ []
  | [], _, hh, _ => by
    obtain ⟨a, ha, -⟩ := hh
    exact absurd ha List.not_mem_nil
  | a :: as, h0, hh, r => by
    show ∃ u x y, p1Pre ((a ++ 0 :: packed as) ++ r) (as.length + 1) = u ++ 0 :: x ∧ unesc a ++ (32 :: spaced as) = u ++ 92 :: y ∧ y ≠ []
    rw [List.append_assoc, List.cons_append]
    cases hb : hitsBug a with
    | true =>
      obtain ⟨u, hu, h⟩ := pre_hit a (h0 a List.mem_cons_self) hb
      refine ⟨u, _, 32 :: spaced as, h _ _, ?_, List.cons_ne_nil _ _⟩
      rw [hu, List.append_assoc, List.singleton_append]
    | false =>
      have hh' : ∃ a' ∈ as, hitsBug a' = true := by
        obtain ⟨x, hx, hxb⟩ := hh
        rcases List.mem_cons.1 hx with e | hx
        · rw [e, hb] at hxb
          cases hxb
        · exact ⟨x, hx, hxb⟩
      obtain ⟨u, x, y, h1, h2, hy⟩ := pass_pre_hit as (fun x hx => h0 x (List.mem_cons_of_mem _ hx)) hh' r
      refine ⟨unesc a ++ 32 :: u, x, y, ?_, ?_, hy⟩
      · rw [pre_clean a (h0 a List.mem_cons_self) hb, h1]
        simp
      · rw [h2]
        simp

/-- The cells in front of the place. -/
theorem getD_front (u w : List Nat) {j : Nat} (hj : j < u.length) : (u ++ w).getD j 0 = u.getD j 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hj]

/-- A text whose last byte is made a NUL goes on, up to a NUL in it, as it did. -/
theorem ended_nul (u x : List Nat) : ∃ w, (u ++ 0 :: x).dropLast ++ [0] = u ++ 0 :: w := by
  cases x with
  | nil => exact ⟨[], by rw [List.dropLast_concat]⟩
  | cons b x => exact ⟨_, dropLast_mid u 0 (List.cons_ne_nil b x)⟩

/-! ## 2. The machine -/

/-- **`p1c_ran_args_full`: `p1c_ran_args`, and how far `user_args` is right.** The premises are those of `p1c_ran_args`: any list of arguments but the empty one, packed in `from` with anything behind them, and a `user_args` with the room that sudo's caller computes. The machine comes back to its caller, and:
- no argument ends in an unescaped backslash, the status is that of a normal return, and `user_args` holds the right text; or
- one does. The status is FAULT or that of a normal return, and at either end there is a place i in `user_args` where the right text has a backslash and `user_args` a NUL, and in front of i `user_args` holds the right text's bytes.
In every case `from`, the 512 cells in front of `user_args` and the M cells behind it are as they were. -/
theorem p1c_ran_args_full {ilen : X86.Op → Nat} (hlen : ∀ o, 1 ≤ ilen o ∧ ilen o ≤ 15) (as : List (List Nat)) (hne : as ≠ []) (h0 : ∀ a ∈ as, ∀ b ∈ a, b ≠ 0 ∧ b < 256)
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
          ((X86.runP (PR ilen size as.length) n s).mem.readN 0x200130000000 8 = 1 ∨ (X86.runP (PR ilen size as.length) n s).mem.readN 0x200130000000 8 = 0) ∧
          ∃ i : Nat, i < Lu ∧ i < (spaced as).length ∧ ((spaced as).dropLast ++ [0]).getD i 0 = 92 ∧
            (X86.runP (PR ilen size as.length) n s).mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 i)) 8 = 0 ∧
            ∀ j : Nat, j < i → (X86.runP (PR ilen size as.length) n s).mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 j)) 8 = BitVec.ofNat 64 (((spaced as).dropLast ++ [0]).getD j 0))) ∧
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
  obtain ⟨n, hret', hor, hF, hA, hB⟩ := p1c_ran_full hlen size as.length hszR (nat_inRange (count_small hl)) (count_word hne hl) (packed as ++ r) hl0 hb hl Lu (by omega) hu M hM hM2 hret h
  rw [word_nat (count_small hl)] at hor
  refine ⟨n, hret', ?_, hF, hA, hB⟩
  by_cases hh : ∃ a ∈ as, hitsBug a = true
  · refine .inr ⟨hh, ?_⟩
    obtain ⟨u, x, y, h1, h2, hy⟩ := pass_pre_hit as h0' hh r
    have hul : u.length < (spaced as).length := by
      rw [h2, List.length_append, List.length_cons]
      omega
    have hT : (spaced as).dropLast ++ [0] = u ++ 92 :: (y.dropLast ++ [0]) := by rw [h2, dropLast_mid u 92 hy]
    have hP : u.length < (u ++ 0 :: x).length := by
      rw [List.length_append, List.length_cons]
      omega
    rcases hor with ⟨S, hS, hSL, h4, -, -, hcell, -⟩ | ⟨-, h4, hcell⟩
    · obtain rfl : u ++ 0 :: x = S := h1.symm.trans (p1Pre_of_out _ _ _ hS)
      obtain ⟨w, hw⟩ := ended_nul u x
      refine ⟨.inr h4, u.length, by omega, hul, ?_, ?_, fun j hj => ?_⟩
      · rw [hT]
        exact getD_mid _ _ _
      · rw [hcell u.length hP, hw, getD_mid]
        first | done | rfl
      · rw [hcell j (by omega), hw, hT, getD_front u _ hj, getD_front u _ hj]
    · rw [h1] at hcell
      refine ⟨.inl h4, u.length, by omega, hul, ?_, ?_, fun j hj => ?_⟩
      · rw [hT]
        exact getD_mid _ _ _
      · rw [hcell u.length (by omega), if_pos hP, getD_mid]
        first | done | rfl
      · rw [hcell j (by omega), if_pos (by omega), hT, getD_front u _ hj, getD_front u _ hj]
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

/-- A machine as run_sudo.c has it: the two arguments `b\` and `a`, packed, and a `user_args` of five cells, the caller's room, which hold 0x77. -/
def cpuA : X86.Cpu :=
  { regs := { r14 := 0x200120000000, rbx := 0x200130000000, r12 := 0x2001000FFFE0, rsp := 0x2001100FFFF8 }, rip := 0x200000000000,
    mem := X86.Mem.empty.writeN 0x2001100FFFF8 0x500000 8 |>.writeN 0x200130000010 0x200100000000 8 |>.writeN 0x200130000018 0x200110000000 8
      |>.writeN 0x2001000FFFE0 0x200200001000 8 |>.writeN 0x2001000FFFE8 5 8 |>.writeN 0x2001000FFFF0 0x200300001000 8 |>.writeN 0x2001000FFFF8 5 8
      |>.writeN 0x200200001000 98 8 |>.writeN 0x200200001008 92 8 |>.writeN 0x200200001010 0 8 |>.writeN 0x200200001018 97 8 |>.writeN 0x200200001020 0 8
      |>.writeN 0x200300001000 0x77 8 |>.writeN 0x200300001008 0x77 8 |>.writeN 0x200300001010 0x77 8 |>.writeN 0x200300001018 0x77 8 |>.writeN 0x200300001020 0x77 8 }

theorem calledA : Called (packed [[98, 92], [97]] ++ []) 5 0x500000 cpuA where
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

/-- **`b\` and `a`:** the right text is `b\`, a space, `a`, NUL. The machine comes back, and `user_args` holds `b`, right, and then a NUL where the backslash should be. No premise is left. -/
theorem p1c_args_closed_full : ∃ n, (X86.runP (PR S2BRan.S4.ilen 5 2) n cpuA).rip = 0x500000 ∧ (X86.runP (PR S2BRan.S4.ilen 5 2) n cpuA).mem.readN 0x200300001000 8 = 98 ∧
    (X86.runP (PR S2BRan.S4.ilen 5 2) n cpuA).mem.readN 0x200300001008 8 = 0 := by
  obtain ⟨n, ⟨-, h2, -⟩, hor, -, -, -⟩ := p1c_ran_args_full S2BRan.S4.ilen_ok [[98, 92], [97]] (by decide) (by decide) [] (by decide) (by decide) 5 (by decide) 5 (by decide) (by decide) 1 (by decide) (by decide) (by decide) calledA
  rcases hor with ⟨hc, -⟩ | ⟨-, -, i, -, hi, hT, hz, hf⟩
  · exact absurd (hc [98, 92] (by decide)) (by decide)
  · have e : ∀ i, i < (spaced [[98, 92], [97]]).length → ((spaced [[98, 92], [97]]).dropLast ++ [0]).getD i 0 = 92 → i = 1 := by decide
    obtain rfl := e i hi hT
    exact ⟨n, h2, hf 0 (by decide), hz⟩

end Brownfield.S2BArgsF

#print axioms Brownfield.S2BArgsF.pass_pre_hit
#print axioms Brownfield.S2BArgsF.p1c_ran_args_full
#print axioms Brownfield.S2BArgsF.p1c_args_closed_full
