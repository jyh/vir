/-
  row 1075 (PREDICTIONS-S4-SUDO-RAN-FIXED): THE PLAIN CODE OF THE FIXED LOOP OF sudo 1.9.5p2 AT THE ADDRESSES WHERE s4/ RAN IT, from the cells of the machine before the call to its cells after it. `p2_ran` names no store, no layout and no term but the program.
  - The layout, the store, the machine at the call (`Called`) and the table of lengths are RanUp.lean's (row 1072).
  - Part 1: the premises on the code, for every `size`, every k and every table of lengths from 1 to 15. Part 2: what the loop leaves, `written`. Part 3: `p2_ran`. Part 4: closed calls on the machine of `p1_ran_closed`. Part 5: the program that s4/EmitSudo.lean prints as `fixed` is this one.
-/
import Brownfield.S2B.RanUp
import Brownfield.S2B.X86UvAny
import Brownfield.S2B.TypedUj

namespace Brownfield.S2BRanV
open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB Brownfield.STU Brownfield.BB
open Brownfield.SU (put vT vF)
open Brownfield.SP2 (p2Out Safe vOut hOut)
open Brownfield.S2BRan (base envLo envTop env0 stkLo rsp0 fr ua Called layFr layUa ffL fuS bsR_ffL wfR plR clR sepR lookFr lookUa inv callR cpu0 called0)
open Brownfield

/-! ## 1. The code -/

section
variable (ilen : X86.Op → Nat) (size k : Int)

def CR : S3.Ctx3 := S3.ctxOfU ilen (lower2T Γu (eTyU size k) []).2 (lower2T Γu (eTyU size k) []).1 base
def PR : X86.Program := S3.lower3u ilen (lower2T Γu (eTyU size k) []).2 (lower2T Γu (eTyU size k) []).1 base

set_option maxRecDepth 200000 in
/-- 26 instructions stand in front of main; the rest by the bound of BytesBound.lean, which builds no list of instructions. -/
theorem size_bound : Nat.ble (15 * (S3.entryStub (S3.mainAddr (CR ilen size k)) ++ S3.exitCode S3.stFault ++ S3.exitCode S3.stOvf ++ S3.exitCode S3.stRes).length
      + gszB (CR ilen size k) (lower2T Γu (eTyU size k) []).1
      + ((lower2T Γu (eTyU size k) []).2.zipIdx.map fun p => gszB (CR ilen size k) p.1.2).sum) (2 ^ 40) = true := by
  by_kernel

theorem bytesR_le (h : ∀ o, ilen o ≤ 15) : S3.bytes (CR ilen size k) (S3.allCode (CR ilen size k) (lower2T Γu (eTyU size k) []).2 (lower2T Γu (eTyU size k) []).1) ≤ 2 ^ 40 := by
  have hC : ∀ o, (CR ilen size k).ilen o ≤ 15 := h
  refine Nat.le_trans (bytes_allCode_le hC _ _) (Nat.le_trans ?_ (Nat.le_of_ble_eq_true (size_bound ilen size k)))
  exact Nat.add_le_add_right (Nat.add_le_add_right (bytes_le_len hC _) _) _

theorem hcanonR (h : ∀ o, ilen o ≤ 15) : ∀ a i, (PR ilen size k).at? a = some i → X86.canonical a = true := by
  intro a i hi
  have hm : (a, i) ∈ S3.asm (CR ilen size k) base (S3.allCode (CR ilen size k) (lower2T Γu (eTyU size k) []).2 (lower2T Γu (eTyU size k) []).1) := X86.at?_mem_at hi
  have hb0 : base.toNat = 0x200000000000 := by decide
  have hb := bytesR_le ilen size k h
  have := asm_at_le _ _ _ (by omega) hm
  exact canonical_of_lt (by omega)

set_option maxRecDepth 200000 in
theorem need_main : Nat.ble (S3.needW (lower2T Γu (eTyU size k) []).1) 2048 = true := by by_kernel

set_option maxRecDepth 200000 in
theorem need_tbl : ((lower2T Γu (eTyU size k) []).2.all fun x => Nat.ble (S3.needW x.2) 2048) = true := by by_kernel

/-- The entry stub's return point. -/
def stubR : W := base + BitVec.ofNat 64 (S3.bytes (CR ilen size k) (S3.stubHead (CR ilen size k)))

end

/-! ## 2. What the loop leaves -/

/-- The bytes in `user_args` at the end: the text with its last byte made a NUL, where the k arguments come to their end inside of the room D; else the first D bytes of the text. -/
def written (S : List Nat) (dn : Bool) (D : Nat) : List Nat := if dn = true ∧ S.length ≤ D then S.dropLast ++ [0] else S.take D

theorem hOut_written (u : Int) (fu : Int → Int) (S : List Nat) (dn : Bool) (D : Nat) : hOut u fu S dn D = put u (written S dn D) fu := by
  unfold hOut written
  by_cases h : dn = true ∧ S.length ≤ D
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]

theorem written_le {S : List Nat} {dn : Bool} {D Lu : Nat} (hu : 0 < Lu) (h : Safe S dn D Lu) : (written S dn D).length ≤ Lu := by
  unfold written
  by_cases hf : dn = true ∧ S.length ≤ D
  · rw [if_pos hf, List.length_append, List.length_dropLast, List.length_singleton]
    have h2 := hf.2
    rcases h with ⟨-, h⟩ | ⟨h, -⟩ <;> omega
  · rw [if_neg hf, List.length_take]
    rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;> omega

/-- A run that is safe has a cell of `from` to read. -/
theorem from_ne {l : List Nat} {K D Lu : Nat} {S : List Nat} {dn : Bool} (hk : K ≠ 0) (hS : p2Out l K = (S, dn)) (h : Safe S dn D Lu) : 0 < l.length := by
  cases l with
  | nil =>
    exfalso
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    have e1 : S = [] := (congrArg Prod.fst hS).symm
    have e2 : dn = false := (congrArg Prod.snd hS).symm
    subst e1 e2
    rcases h with ⟨h, -⟩ | ⟨h, -⟩
    · cases h
    · exact absurd h (Nat.not_lt_zero _)
  | cons b l => exact Nat.succ_pos _

/-! ## 3. The run -/

/-- **`p2_ran`: THE CODE OF THE FIXED LOOP, CALLED AS s4/ CALLED IT.** l is any list of bytes, `size` and k any numbers of the signed 64-bit range, k not 0, `ilen` any table of lengths from 1 to 15, and `user_args` has at least one cell. (S, dn) is what one pass over l gives for k arguments: the bytes that the loop writes with room without end, and
whether it comes to the end of the arguments. On the whole domain on which the source is safe (`Safe`) the machine comes back to its caller with the status of a normal return; the answer is 1, 0 (`user_args`, at offset 0) where the arguments come to their end inside of the room, else 0, 0 (NULL); the bytes `written` are in
`user_args`, the cells behind them are as they were, and l is still in `from`. -/
theorem p2_ran {ilen : X86.Op → Nat} (hlen : ∀ o, 1 ≤ ilen o ∧ ilen o ≤ 15) (size k : Int) (hszR : inRange size = true) (hkR : inRange k = true) (hk : (BitVec.ofInt 64 k).toNat ≠ 0)
    (l : List Nat) (hb : ∀ b ∈ l, b < 256) (hl2 : l.length ≤ 2 ^ 20) (Lu : Nat) (hu : 0 < Lu) (hu2 : Lu ≤ 2 ^ 20) (S : List Nat) (dn : Bool) (hS : p2Out l (BitVec.ofInt 64 k).toNat = (S, dn))
    (hL : Safe S dn (BitVec.ofInt 64 size).toNat Lu)
    {ret0 : W} (hret : X86.canonical ret0 = true) {s : X86.Cpu} (h : Called l Lu ret0 s) :
    ∃ n, (X86.runP (PR ilen size k) n s).stopped = false ∧ (X86.runP (PR ilen size k) n s).rip = ret0 ∧ (X86.runP (PR ilen size k) n s).regs.get .rsp = 0x200110100000 ∧
      (X86.runP (PR ilen size k) n s).mem.readN 0x200130000000 8 = 0 ∧
      (X86.runP (PR ilen size k) n s).mem.readN 0x200120000000 8 = (if dn = true ∧ S.length ≤ (BitVec.ofInt 64 size).toNat then 1 else 0) ∧ (X86.runP (PR ilen size k) n s).mem.readN 0x200120000008 8 = 0 ∧
      (∀ i : Nat, i < (written S dn (BitVec.ofInt 64 size).toNat).length →
        (X86.runP (PR ilen size k) n s).mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 i)) 8 = BitVec.ofNat 64 ((written S dn (BitVec.ofInt 64 size).toNat).getD i 0)) ∧
      (∀ i : Nat, (written S dn (BitVec.ofInt 64 size).toNat).length ≤ i → i < Lu →
        (X86.runP (PR ilen size k) n s).mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 i)) 8 = s.mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 i)) 8) ∧
      ∀ i : Nat, i < l.length → (X86.runP (PR ilen size k) n s).mem.readN (cellAddr 0x200200001000 (BitVec.ofNat 64 i)) 8 = BitVec.ofNat 64 (l.getD i 0) := by
  have hl : 0 < l.length := from_ne hk hS hL
  have hWl := written_le hu hL
  have hw := wfR (s := s) hl hl2 hu hu2
  have hpl := plR (s := s) hl hl2 hu hu2
  have hcl := clR (s := s) hl hl2 hu hu2 hb
  have hlo : ∀ p n, (S2BRan.stR l Lu s).R.lookup p = some n → fr ≤ p := fun p n hp => by
    rcases inv hl hl2 hu hu2 hp with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact Int.le_refl _
    · unfold fr ua; omega
  have hbytes := bytesR_le ilen size k fun o => (hlen o).2
  obtain ⟨σ', n, ws, m', hR, hv, hua, hfr⟩ := Brownfield.S2BXV.p2_x86_any_out_reaches ua fr size k Lu l.length (fuS s) (ffL l) S dn hszR hkR hk (by rw [bsR_ffL l hb]; exact hS) hL
    (S2BRan.stR l Lu s) Store.empty (sepR hl hl2 hu hu2) (disj_empty _) (by rw [union_empty]; exact hw) (by rw [union_empty]; exact hpl) (by rw [union_empty]; exact hcl)
    (by rw [union_empty]; exact lookFr hl hl2 hu hu2) (by rw [union_empty]; exact lookUa hl hl2 hu hu2)
    (ilen := ilen) (base := base) (C := CR ilen size k) (p := PR ilen size k) (Ly := S2BRan.layU (stubR ilen size k) ret0 (VIRBridge.Live (S2BRan.stR l Lu s) scaleLay)) rfl rfl (fun o => (hlen o).1)
    (Nat.lt_of_le_of_lt hbytes (by decide)) (Nat.le_of_ble_eq_true (need_main size k)) (fun x hx => Nat.le_of_ble_eq_true (List.all_eq_true.1 (need_tbl size k) x hx))
    (S2BRan.layU_ok hw hpl hcl hlo) (hcanonR ilen size k fun o => (hlen o).2) hret rfl (cpu := s) (by rw [union_empty]; exact callR hl hl2 hu hu2 hb _ h) h.rip (by rw [union_empty]; exact fun _ h => h)
    (by show 8 * 54 ≤ env0.toNat - envLo.toNat; decide) (by show 16 * (1 + 2) + 8 ≤ rsp0.toNat + 8 - stkLo.toNat; decide)
  simp only [S3.R3] at hR
  obtain ⟨⟨r1, r2, r3, r4⟩, -, -, hW⟩ := hR
  have hws : ws = [if dn = true ∧ S.length ≤ (BitVec.ofInt 64 size).toNat then 1 else 0, 0] := by
    by_cases hf : dn = true ∧ S.length ≤ (BitVec.ofInt 64 size).toNat
    · rw [vOut, if_pos hf] at hv
      have hv' : VIRC.B.VRel (lower2T Γu (eTyU size k) []).2 scaleLay σ' (Ty.prod (Ty.base BTy.bool) (Ty.base BTy.int)) (Val.pair (Val.const (.bool true)) (Val.const (.int 0))) ws := hv
      rw [if_pos hf]
      cases hv' with
      | pair h1 h2 => cases h1; cases h2; rfl
    · rw [vOut, if_neg hf] at hv
      have hv' : VIRC.B.VRel (lower2T Γu (eTyU size k) []).2 scaleLay σ' (Ty.prod (Ty.base BTy.bool) (Ty.base BTy.int)) (Val.pair (Val.const (.bool false)) (Val.const (.int 0))) ws := hv
      rw [if_neg hf]
      cases hv' with
      | pair h1 h2 => cases h1; cases h2; rfl
  subst hws
  rw [layUa, hOut_written] at hua
  rw [layFr] at hfr
  refine ⟨n, r1, r2, r3, r4, ?_, ?_, fun i hi => ?_, fun i h1 h2 => ?_, fun i hi => ?_⟩
  · exact hW 0 (show 0 < 2 by decide)
  · exact hW 1 (show 1 < 2 by decide)
  · rw [hua i (by omega)]
    show BitVec.ofInt 64 (if ua ≤ ua + (i : Int) ∧ ua + (i : Int) < ua + ((written S dn (BitVec.ofInt 64 size).toNat).length : Int) then (((written S dn (BitVec.ofInt 64 size).toNat).getD (ua + (i : Int) - ua).toNat 0 : Nat) : Int) else _) = _
    rw [if_pos ⟨by omega, by omega⟩, show (ua + (i : Int) - ua).toNat = i by omega, BitVec.ofInt_natCast]
  · rw [hua i h2]
    show BitVec.ofInt 64 (if ua ≤ ua + (i : Int) ∧ ua + (i : Int) < ua + ((written S dn (BitVec.ofInt 64 size).toNat).length : Int) then _ else (s.mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 (ua + (i : Int) - ua).toNat)) 8).toInt) = _
    rw [if_neg (by omega), show (ua + (i : Int) - ua).toNat = i by omega, BitVec.ofInt_toInt]
  · rw [hfr i hi]
    show BitVec.ofInt 64 (((l.getD (fr + (i : Int) - fr).toNat 0 : Nat) : Int)) = _
    rw [show (fr + (i : Int) - fr).toNat = i by omega, BitVec.ofInt_natCast]

/-! ## 4. Closed calls, on the machine of `p1_ran_closed` -/

/-- **`size` 2:** the answer is `user_args`, and it holds the right text, `\` NUL, where the old loop's code left NUL `a` NUL. The third cell holds the 0x77 that it held. -/
theorem p2_ran_closed : ∃ n, (X86.runP (PR S2BRan.S4.ilen 2 1) n cpu0).rip = 0x500000 ∧ (X86.runP (PR S2BRan.S4.ilen 2 1) n cpu0).mem.readN 0x200130000000 8 = 0 ∧
    (X86.runP (PR S2BRan.S4.ilen 2 1) n cpu0).mem.readN 0x200120000000 8 = 1 ∧
    (X86.runP (PR S2BRan.S4.ilen 2 1) n cpu0).mem.readN 0x200300001000 8 = 92 ∧ (X86.runP (PR S2BRan.S4.ilen 2 1) n cpu0).mem.readN 0x200300001008 8 = 0 ∧
    (X86.runP (PR S2BRan.S4.ilen 2 1) n cpu0).mem.readN 0x200300001010 8 = 0x77 := by
  obtain ⟨n, -, h2, -, h4, h5, -, hc, hr, -⟩ := p2_ran S2BRan.S4.ilen_ok 2 1 (by decide) (by decide) (by decide) [92, 0, 97, 0] (by decide) (by decide) 4 (by decide) (by decide) [92, 32] true (by decide) (.inl ⟨rfl, by decide⟩) (by decide) called0
  exact ⟨n, h2, h4, h5, hc 0 (by decide), hc 1 (by decide), (hr 2 (by decide) (by decide)).trans (by decide +kernel)⟩

/-- **`size` 1:** the text does not fit; the answer is NULL, the one byte that fits is there, and the second cell holds the 0x77 that it held. -/
theorem p2_ran_null : ∃ n, (X86.runP (PR S2BRan.S4.ilen 1 1) n cpu0).rip = 0x500000 ∧ (X86.runP (PR S2BRan.S4.ilen 1 1) n cpu0).mem.readN 0x200130000000 8 = 0 ∧
    (X86.runP (PR S2BRan.S4.ilen 1 1) n cpu0).mem.readN 0x200120000000 8 = 0 ∧
    (X86.runP (PR S2BRan.S4.ilen 1 1) n cpu0).mem.readN 0x200300001000 8 = 92 ∧ (X86.runP (PR S2BRan.S4.ilen 1 1) n cpu0).mem.readN 0x200300001008 8 = 0x77 := by
  obtain ⟨n, -, h2, -, h4, h5, -, hc, hr, -⟩ := p2_ran S2BRan.S4.ilen_ok 1 1 (by decide) (by decide) (by decide) [92, 0, 97, 0] (by decide) (by decide) 4 (by decide) (by decide) [92, 32] true (by decide) (.inl ⟨rfl, by decide⟩) (by decide) called0
  exact ⟨n, h2, h4, h5, hc 0 (by decide), (hr 1 (by decide) (by decide)).trans (by decide +kernel)⟩

/-! ## 5. The program that was printed -/

namespace S4E
/-- The word program at (size, k). *(EmitSudo.lean's text; tools/mk_ran_uj.py compares the two.)* -/
def low (which : String) (size k : Int) :=
  if which == "fixed" then lower2T Γu (eTyU size k) [] else if which == "fixedj" then lower2T Γuj (eTyUj size k) [] else lower2T Γp (eTyUp size k) []
end S4E

theorem low_fixed (size k : Int) : S4E.low "fixed" size k = lower2T Γu (eTyU size k) [] := by
  unfold S4E.low
  rw [if_pos (by decide)]

/-- **What EmitSudo.lean prints as `fixed` is the program of `p2_ran`,** at every `size` and k, with the lengths that it prints by. -/
theorem p2v_prog (size k : Int) : S3.lower3B false S2BRan.S4.ilen (S4E.low "fixed" size k).2 (S4E.low "fixed" size k).1 base = PR S2BRan.S4.ilen size k := by
  rw [low_fixed]
  rfl

end Brownfield.S2BRanV

#print axioms Brownfield.S2BRanV.size_bound
#print axioms Brownfield.S2BRanV.p2_ran
#print axioms Brownfield.S2BRanV.p2_ran_closed
#print axioms Brownfield.S2BRanV.p2_ran_null
#print axioms Brownfield.S2BRanV.p2v_prog
