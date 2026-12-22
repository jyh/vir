/-
  row 1087 (PREDICTIONS-CARES-RAN): THE NAME WRITER OF c-ares 1.11.0 (CVE-2016-5180), COMPILED WITH BOUNDS CHECKS, AT THE ADDRESSES WHERE s4/ RAN IT, ON EVERY NAME AND IN EVERY BUFFER up to 2^20 cells, from the cells of the machine before the call to its cells after it. `wvc_ran` names no store, no layout and no term but the program.
  - Part 1: the premises on the code, RanUc.lean's text for this program. Part 2: a name in cells: the bytes that the writer reads, and that its labels are short because the name is. Part 3: the answer as a word.
  - Part 4: `wvc_ran`. The store is RanUc.lean's: the name, the buffer, the 512 cells in front of the buffer and M cells behind it, with whatever the machine has in them.
  - Part 5: closed calls: `\.` in two cells, which is what 1.11.0 allots, and in three. Part 6: the program that s4/EmitCares.lean prints as `chk` is this one.
  What it does NOT say: that the name is as it was, and what the buffer holds, when the call ends in FAULT.
-/
import Brownfield.S2B.X86EvChk
import Brownfield.S2B.RanUc

namespace Brownfield.S2BRanE
open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB Brownfield.STU Brownfield.BB
open Brownfield.SL (NoZ)
open Brownfield.SU (put bsN bsR byt)
open Brownfield.CS (enc retC lab_len)
open Brownfield.CP (labsLt)
open Brownfield.S2BRan (base envLo env0 stkLo rsp0 fr ua Called regF regF_at layFr layUa ffL fuS wfR plR clR sepR lookFr lookUa callR)
open Brownfield.S2BRanC (aroundS wfA plA clA heldA apB heldR held_union leftH mc mc_at rep_of_held call_live behind_addr front_addr)
open Brownfield

/-! ## 1. The code -/

section
variable (ilen : X86.Op → Nat)

def CR : S3.Ctx3 := S3.ctxOf ilen (lower2T Γw eTyW []).2 (lower2T Γw eTyW []).1 base
def PR : X86.Program := S3.lower3 ilen (lower2T Γw eTyW []).2 (lower2T Γw eTyW []).1 base

set_option maxRecDepth 200000 in
/-- 26 instructions stand in front of main; the rest by the bound of BytesBound.lean, which builds no list of instructions. -/
theorem size_bound : Nat.ble (15 * (S3.entryStub (S3.mainAddr (CR ilen)) ++ S3.exitCode S3.stFault ++ S3.exitCode S3.stOvf ++ S3.exitCode S3.stRes).length
      + gszB (CR ilen) (lower2T Γw eTyW []).1
      + ((lower2T Γw eTyW []).2.zipIdx.map fun p => gszB (CR ilen) p.1.2).sum) (2 ^ 40) = true := by
  by_kernel

theorem bytesR_le (h : ∀ o, ilen o ≤ 15) : S3.bytes (CR ilen) (S3.allCode (CR ilen) (lower2T Γw eTyW []).2 (lower2T Γw eTyW []).1) ≤ 2 ^ 40 := by
  have hC : ∀ o, (CR ilen).ilen o ≤ 15 := h
  refine Nat.le_trans (bytes_allCode_le hC _ _) (Nat.le_trans ?_ (Nat.le_of_ble_eq_true (size_bound ilen)))
  exact Nat.add_le_add_right (Nat.add_le_add_right (bytes_le_len hC _) _) _

theorem hcanonR (h : ∀ o, ilen o ≤ 15) : ∀ a i, (PR ilen).at? a = some i → X86.canonical a = true := by
  intro a i hi
  have hm : (a, i) ∈ S3.asm (CR ilen) base (S3.allCode (CR ilen) (lower2T Γw eTyW []).2 (lower2T Γw eTyW []).1) := X86.at?_mem_at hi
  have hb0 : base.toNat = 0x200000000000 := by decide
  have hb := bytesR_le ilen h
  have := asm_at_le _ _ _ (by omega) hm
  exact canonical_of_lt (by omega)

/-- The entry stub's return point. -/
def stubR : W := base + BitVec.ofNat 64 (S3.bytes (CR ilen) (S3.stubHead (CR ilen)))

end

set_option maxRecDepth 200000 in
theorem need_main : Nat.ble (S3.needW (lower2T Γw eTyW []).1) 2048 = true := by by_kernel

set_option maxRecDepth 200000 in
theorem need_tbl : ((lower2T Γw eTyW []).2.all fun x => Nat.ble (S3.needW x.2) 2048) = true := by by_kernel

/-! ## 2. A name in cells -/

theorem ffL_at (l : List Nat) (i : Nat) : ffL l (fr + (i : Int)) = ((l.getD i 0 : Nat) : Int) := by
  show ((l.getD (fr + (i : Int) - fr).toNat 0 : Nat) : Int) = _
  rw [show (fr + (i : Int) - fr).toNat = i by omega]

/-- A cell of the name in front of its NUL. -/
theorem getD_name (nm t : List Nat) {i : Nat} (hi : i < nm.length) : (nm ++ t).getD i 0 = nm[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
  first | done | rfl

theorem bsN_name (nm t : List Nat) (hb : ∀ b ∈ nm, b < 256) : ∀ (n j : Nat), j + n = nm.length → bsN fr (ffL (nm ++ t)) n (j : Int) = nm.drop j
  | 0, j, h => by rw [List.drop_eq_nil_of_le (by omega)]; rfl
  | n + 1, j, h => by
    have hj : j < nm.length := by omega
    have hv : byt fr (ffL (nm ++ t)) (j : Int) = nm[j] := by
      have hlt := hb _ (List.getElem_mem hj)
      show (BitVec.ofInt 8 (ffL (nm ++ t) (fr + (j : Int)))).toNat = _
      rw [ffL_at, getD_name nm t hj, BitVec.ofInt_natCast, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt hlt
    show byt fr (ffL (nm ++ t)) (j : Int) :: bsN fr (ffL (nm ++ t)) n ((j : Int) + 1) = _
    rw [hv, show ((j : Int) + 1) = ((j + 1 : Nat) : Int) by omega, bsN_name nm t hb n (j + 1) (by omega), List.drop_eq_getElem_cons hj]

/-- The writer reads the name's bytes, whatever lies behind them. -/
theorem bsR_name (nm t : List Nat) (hb : ∀ b ∈ nm, b < 256) : bsR fr (ffL (nm ++ t)) (nm.length : Int) 0 = nm := by
  have h := bsN_name nm t hb nm.length 0 (by omega)
  show bsN fr (ffL (nm ++ t)) ((nm.length : Int) - 0).toNat 0 = nm
  rw [show ((nm.length : Int) - 0).toNat = nm.length by omega]
  exact h

theorem zero_at (nm r : List Nat) : BitVec.ofInt 8 (ffL (nm ++ 0 :: r) (fr + (nm.length : Int))) = 0 := by
  have hg : (nm ++ 0 :: r).getD nm.length 0 = 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    first | done | rfl
  rw [ffL_at, hg]
  first | done | rfl

theorem noZ_name (nm r : List Nat) (h0 : ∀ b ∈ nm, b ≠ 0 ∧ b < 256) : NoZ fr (ffL (nm ++ 0 :: r)) (nm.length : Int) := by
  intro j hj0 hj he
  obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le hj0
  have hi : i < nm.length := by omega
  obtain ⟨h1, h2⟩ := h0 _ (List.getElem_mem hi)
  rw [ffL_at, getD_name nm _ hi, BitVec.ofInt_natCast] at he
  have e : nm[i] % 2 ^ 8 = 0 := (BitVec.toNat_ofNat ..).symm.trans (congrArg BitVec.toNat he)
  omega

/-- A name of fewer than B bytes has no label of B bytes. So the length of the name is all that `wvc_ran` asks. -/
theorem labs_short (B : Nat) : ∀ (n : Nat) (s : List Nat), s.length ≤ n → n < B → labsLt B s
  | _, [], _, _ => Brownfield.CP.labsLt_nil B
  | 0, _ :: _, h, _ => absurd h (Nat.not_succ_le_zero _)
  | n + 1, b :: t, h, hB => by
    have hl := lab_len (b :: t)
    rw [List.length_cons] at h hl
    rw [labsLt]
    by_cases h46 : b = 46
    · rw [if_pos h46]
      exact True.intro
    · rw [if_neg h46]
      refine ⟨by omega, Or.inr (labs_short B n _ ?_ (by omega))⟩
      rw [List.length_drop]
      omega

/-! ## 3. The answer as a word -/

/-- The writer's 32-bit answer in a 64-bit word: the length, or -1 as 4294967295. -/
theorem retC_word (x : List Nat × Bool) (h : x.1.length < 2 ^ 32) :
    (retC x).setWidth 64 = if x.2 = true then BitVec.ofNat 64 x.1.length else 0xFFFFFFFF := by
  obtain ⟨o, b⟩ := x
  cases b with
  | true =>
    show (BitVec.ofNat 32 o.length).setWidth 64 = BitVec.ofNat 64 o.length
    have h' : o.length < 2 ^ 32 := h
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  | false =>
    show (BitVec.ofInt 32 (-1)).setWidth 64 = (0xFFFFFFFF : BitVec 64)
    decide

/-! ## 4. The run -/

/-- What `Held` says of the cells around the buffer (the text is `p1c_ran`'s). -/
theorem around_cells {Lu M : Nat} {s : X86.Cpu} (hu2 : Lu ≤ 2 ^ 20) (hM : 0 < M) (hM2 : M ≤ 2 ^ 20) {mem : X86.Mem} (H : S2BXC.Held (aroundS Lu M s) mem) :
    (∀ i : Nat, i < 512 → mem.readN (cellAddr 0x200300000000 (BitVec.ofNat 64 i)) 8 = s.mem.readN (cellAddr 0x200300000000 (BitVec.ofNat 64 i)) 8) ∧
      ∀ i : Nat, i < M → mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 (Lu + i))) 8 = s.mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 (Lu + i))) 8 := by
  have djA := disj_of_apart (wf_region (by decide) (regF_at (ua - 512) 512 (mc s (ua - 512)))) (wf_region hM (regF_at (ua + (Lu : Int)) M (mc s (ua + (Lu : Int))))) S2BRanC.apA
  constructor
  · intro i hi
    have hin : Store.InRegion (ua - 512 + (i : Int)) (ua - 512) 512 := by unfold Store.InRegion; omega
    have hv := leftH (σq := regF (ua - 512) 512 (mc s (ua - 512))) (σf := regF (ua + (Lu : Int)) M (mc s (ua + (Lu : Int)))) (a := ua - 512 + (i : Int)) (v := mc s (ua - 512) (ua - 512 + (i : Int))) (by rw [(regF_at _ _ _).2, if_pos hin])
    have e := H (ua - 512) 512 (lookupR_left (region_lookup (regF_at _ _ _))) i hi _ hv
    rw [mc_at, front_addr] at e
    exact e
  · intro i hi
    have hin : Store.InRegion (ua + (Lu : Int) + (i : Int)) (ua + (Lu : Int)) M := by unfold Store.InRegion; omega
    have hv := S2BXC.frameH djA (a := ua + (Lu : Int) + (i : Int)) (v := mc s (ua + (Lu : Int)) (ua + (Lu : Int) + (i : Int))) (by rw [(regF_at _ _ _).2, if_pos hin])
    have e := H (ua + (Lu : Int)) M (S2BXC.frameR djA (region_lookup (regF_at _ _ _))) i hi _ hv
    rw [mc_at, behind_addr hu2 (by omega)] at e
    exact e

/-- **`wvc_ran`: THE NAME WRITER OF c-ares 1.11.0, COMPILED WITH BOUNDS CHECKS AND CALLED AS s4/ CALLED IT, ON EVERY NAME.** nm is any list of bytes without a NUL, r any bytes behind its NUL, `ilen` any table of lengths from 1 to 15; the buffer has Lu cells, one at least, with whatever is in them; the name with what is behind it, the buffer, and the M cells behind the buffer have at most 2^20 cells each.
The machine comes back to its caller, and one of two things holds, by the bytes that the specification `enc` writes for the name.
They fit the buffer: then the status is that of a normal return, the answer is their number, or 4294967295 (-1 in 32 bits) where the name is refused, they stand in the buffer from its start, its other cells are as they were, and so is the name.
Or they do not fit: then the status is FAULT. In both cases the 512 cells in front of the buffer and the M cells behind it are as they were: the overflow of the CVE does not happen. -/
theorem wvc_ran {ilen : X86.Op → Nat} (hlen : ∀ o, 1 ≤ ilen o ∧ ilen o ≤ 15) (nm r : List Nat) (h0 : ∀ b ∈ nm, b ≠ 0 ∧ b < 256) (hr : ∀ b ∈ r, b < 256)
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
  have hll : (nm ++ 0 :: r).length = nm.length + (r.length + 1) := by rw [List.length_append, List.length_cons]
  have hl : 0 < (nm ++ 0 :: r).length := by omega
  have hb : ∀ b ∈ nm ++ 0 :: r, b < 256 := by
    intro b hb
    rcases List.mem_append.1 hb with h1 | h1
    · exact (h0 b h1).2
    · rcases List.mem_cons.1 h1 with e | h1
      · rw [e]; decide
      · exact hr b h1
  have hbs := bsR_name nm (0 :: r) fun b hb => (h0 b hb).2
  have w1 := wfR (s := s) hl hl2 hu hu2
  have w2 := wfA (Lu := Lu) (s := s) hM
  have ap := apB (l := nm ++ 0 :: r) (Lu := Lu) (M := M) (s := s) hl2
  have dj := disj_of_apart w1 w2 ap
  have hw := wf_union w1 w2 ap
  have hpl := placed_union (plR (s := s) hl hl2 hu hu2) (plA (Lu := Lu) (M := M) (s := s) hu2 hM2)
  have hcl := cells_union (clR (s := s) hl hl2 hu hu2 hb) (clA (Lu := Lu) (M := M) (s := s))
  have hH := held_union w1 dj w2 (heldR hl hl2 hu hu2 h) (heldA (Lu := Lu) (M := M) (s := s) hM)
  have hlo : ∀ p n, (S2BRan.stR (nm ++ 0 :: r) Lu s ⊎ aroundS Lu M s).R.lookup p = some n → fr ≤ p := fun p n hp => by
    rcases lookupU hp with hp | hp
    · rcases S2BRan.inv hl hl2 hu hu2 hp with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact Int.le_refl _
      · unfold fr ua; omega
    · rcases lookupU hp with hp | hp
      · obtain ⟨rfl, -⟩ := region_inv (regF_at _ _ _) hp
        unfold fr ua; omega
      · obtain ⟨rfl, -⟩ := region_inv (regF_at _ _ _) hp
        unfold fr ua; omega
  have hbytes := bytesR_le ilen fun o => (hlen o).2
  have hfR := lookupR_left (σ₂ := aroundS Lu M s) (lookFr (s := s) hl hl2 hu hu2)
  have huR := lookupR_left (σ₂ := aroundS Lu M s) (lookUa (s := s) hl hl2 hu hu2)
  have hD : S3.DriverCall (S2BRan.layU (stubR ilen) ret0 (VIRBridge.Live (S2BRan.stR (nm ++ 0 :: r) Lu s ⊎ aroundS Lu M s) scaleLay)) [scaleLay fr, BitVec.ofNat 64 (nm ++ 0 :: r).length, scaleLay ua, BitVec.ofNat 64 Lu]
      (scaleMem (S2BRan.stR (nm ++ 0 :: r) Lu s ⊎ aroundS Lu M s)) s := by
    have d := callR hl hl2 hu hu2 hb (stubR ilen) h
    exact call_live d (rep_of_held hw hpl hcl hH)
  have hnm := Nat.le_of_ble_eq_true need_main
  have hnt : ∀ x ∈ (lower2T Γw eTyW []).2, S3.needW x.2 ≤ 2048 := fun x hx => Nat.le_of_ble_eq_true (List.all_eq_true.1 need_tbl x hx)
  have hE : 8 * 46 ≤ env0.toNat - envLo.toNat := by decide
  have hT : 16 * (1 + 2) + 8 ≤ rsp0.toNat + 8 - stkLo.toNat := by decide
  have hzL : (nm.length : Int) < ((nm ++ 0 :: r).length : Int) := by omega
  have hlab : labsLt (2 ^ 31) (bsR fr (ffL (nm ++ 0 :: r)) (nm.length : Int) 0) := by
    rw [hbs]
    exact labs_short (2 ^ 31) nm.length nm (Nat.le_refl _) (by omega)
  by_cases hL : (enc nm).1.length ≤ Lu
  · obtain ⟨n, σ', ws, m', hR, hv, hua, hfr, hA⟩ := S2BXE.wvc_done ua fr (nm.length : Int) Lu (nm ++ 0 :: r).length (fuS s) (ffL (nm ++ 0 :: r)) (by omega) hzL (zero_at nm r) (noZ_name nm r h0) hlab
      (by rw [hbs]; omega) (S2BRan.stR (nm ++ 0 :: r) Lu s) (aroundS Lu M s) (sepR hl hl2 hu hu2) dj hw hpl hcl hfR huR
      (ilen := ilen) (base := base) (C := CR ilen) (p := PR ilen) (Ly := S2BRan.layU (stubR ilen) ret0 (VIRBridge.Live (S2BRan.stR (nm ++ 0 :: r) Lu s ⊎ aroundS Lu M s) scaleLay)) rfl rfl (fun o => (hlen o).1)
      (Nat.lt_of_le_of_lt hbytes (by decide)) hnm hnt (S2BRan.layU_ok hw hpl hcl hlo) (hcanonR ilen fun o => (hlen o).2) hret rfl (cpu := s) hD h.rip (fun _ h => h) hE hT
    rw [hbs] at hv
    simp only [S3.R3] at hR
    obtain ⟨⟨r1, r2, r3, r4⟩, -, -, hW⟩ := hR
    have hv' : VIRC.B.VRel (lower2T Γw eTyW []).2 scaleLay σ' (Ty.base (BTy.bits .w32)) (Val.const (.bits .w32 (retC (enc nm)))) ws := hv
    have hws : ws = [(retC (enc nm)).setWidth 64] := by
      cases hv' with
      | bits => rfl
    subst hws
    rw [layUa] at hua
    rw [layFr] at hfr
    have hc := around_cells hu2 hM hM2 hA
    have hput : ∀ i : Nat, i < Lu → (X86.runP (PR ilen) n s).mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 i)) 8 =
        BitVec.ofInt 64 (if ua ≤ ua + (i : Int) ∧ ua + (i : Int) < ua + ((enc nm).1.length : Int) then (((enc nm).1.getD (ua + (i : Int) - ua).toNat 0 : Nat) : Int)
          else (s.mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 (ua + (i : Int) - ua).toNat)) 8).toInt) := by
      intro i hi
      rw [hua i hi, hbs]
      first | done | rfl
    refine ⟨n, ⟨r1, r2, r3⟩, .inl ⟨hL, r4, ?_, fun i hi => ?_, fun i h1 h2 => ?_, fun i hi => ?_⟩, hc.1, hc.2⟩
    · exact Eq.trans (hW 0 (show 0 < 1 by decide)) (retC_word (enc nm) (by omega))
    · rw [hput i (by omega), if_pos ⟨by omega, by omega⟩, show (ua + (i : Int) - ua).toNat = i by omega, BitVec.ofInt_natCast]
    · rw [hput i h2, if_neg (by omega), show (ua + (i : Int) - ua).toNat = i by omega, BitVec.ofInt_toInt]
    · rw [hfr i hi, ffL_at, BitVec.ofInt_natCast]
  · obtain ⟨n, m', hR, hA⟩ := S2BXE.wvc_fault ua fr (nm.length : Int) Lu (nm ++ 0 :: r).length (fuS s) (ffL (nm ++ 0 :: r)) (by omega) hzL (zero_at nm r) (noZ_name nm r h0) hlab
      (by rw [hbs]; omega) (Or.inl (by unfold fr ua; omega)) (S2BRan.stR (nm ++ 0 :: r) Lu s) (aroundS Lu M s) (sepR hl hl2 hu hu2) dj hw hpl hcl hfR huR
      (ilen := ilen) (base := base) (C := CR ilen) (p := PR ilen) (Ly := S2BRan.layU (stubR ilen) ret0 (VIRBridge.Live (S2BRan.stR (nm ++ 0 :: r) Lu s ⊎ aroundS Lu M s) scaleLay)) rfl rfl (fun o => (hlen o).1)
      (Nat.lt_of_le_of_lt hbytes (by decide)) hnm hnt (S2BRan.layU_ok hw hpl hcl hlo) (hcanonR ilen fun o => (hlen o).2) hret rfl (cpu := s) hD h.rip (fun _ h => h) hE hT
    simp only [S3.R3] at hR
    obtain ⟨⟨r1, r2, r3, r4⟩, -⟩ := hR
    have hc := around_cells hu2 hM hM2 hA
    exact ⟨n, ⟨r1, r2, r3⟩, .inr ⟨by omega, r4⟩, hc.1, hc.2⟩

/-! ## 5. Closed calls on `\.`, the shortest name that ends in an escaped dot (the advisory of CVE-2016-5180 has `hello\.`) -/

/-- A machine as run_cares.c has it: `\.` and its NUL in the name's cells, a buffer of Lu cells. The four cells from the buffer's start hold run_cares.c's pattern: an empty memory reads as 0, and 0 is the byte that the unchecked writer leaves behind the two cells, so without a pattern "as it was" would hold of that writer too (row 1089). -/
def cpuD (Lu : W) : X86.Cpu :=
  { regs := { r14 := 0x200120000000, rbx := 0x200130000000, r12 := 0x2001000FFFE0, rsp := 0x2001100FFFF8 }, rip := 0x200000000000,
    mem := X86.Mem.empty.writeN 0x2001100FFFF8 0x500000 8 |>.writeN 0x200130000010 0x200100000000 8 |>.writeN 0x200130000018 0x200110000000 8
      |>.writeN 0x2001000FFFE0 0x200200001000 8 |>.writeN 0x2001000FFFE8 3 8 |>.writeN 0x2001000FFFF0 0x200300001000 8 |>.writeN 0x2001000FFFF8 Lu 8
      |>.writeN 0x200200001000 92 8 |>.writeN 0x200200001008 46 8 |>.writeN 0x200200001010 0 8
      |>.writeN 0x200300001000 0xA5A5A5A5A5A5A5A5 8 |>.writeN 0x200300001008 0xA5A5A5A5A5A5A5A5 8 |>.writeN 0x200300001010 0xA5A5A5A5A5A5A5A5 8 |>.writeN 0x200300001018 0xA5A5A5A5A5A5A5A5 8 }

theorem calledD2 : Called ([92, 46] ++ 0 :: []) 2 0x500000 (cpuD 2) where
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

theorem calledD3 : Called ([92, 46] ++ 0 :: []) 3 0x500000 (cpuD 3) where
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

/-- The specification writes three bytes for `\.`: 1, the dot, 0. -/
theorem encDot : enc [92, 46] = ([1, 46, 0], true) := by simp [enc, Brownfield.CS.encW, Brownfield.CS.lab]

/-- **`\.` in the two cells that 1.11.0 allots:** the machine is back with the status FAULT, and the cell behind the buffer holds the pattern that it held. The unchecked writer leaves a 0 there. -/
theorem wvc_closed_fault : ∃ n, (X86.runP (PR S2BRan.S4.ilen) n (cpuD 2)).rip = 0x500000 ∧ (X86.runP (PR S2BRan.S4.ilen) n (cpuD 2)).mem.readN 0x200130000000 8 = 1 ∧
    (X86.runP (PR S2BRan.S4.ilen) n (cpuD 2)).mem.readN 0x200300001010 8 = 0xA5A5A5A5A5A5A5A5 := by
  obtain ⟨n, ⟨-, h2, -⟩, hor, -, hB⟩ := wvc_ran S2BRan.S4.ilen_ok [92, 46] [] (by decide) (by decide) (by decide) 2 (by decide) (by decide) 1 (by decide) (by decide) (by decide) calledD2
  rw [encDot] at hor
  rcases hor with ⟨hc, -⟩ | ⟨-, h4⟩
  · exact absurd hc (by decide)
  · exact ⟨n, h2, h4, (hB 0 (by decide)).trans (by decide +kernel)⟩

/-- **`\.` in three cells:** a normal return, the answer 3, 1, 46, 0 in the buffer, and the pattern in the cell behind it. -/
theorem wvc_closed_done : ∃ n, (X86.runP (PR S2BRan.S4.ilen) n (cpuD 3)).rip = 0x500000 ∧ (X86.runP (PR S2BRan.S4.ilen) n (cpuD 3)).mem.readN 0x200130000000 8 = 0 ∧
    (X86.runP (PR S2BRan.S4.ilen) n (cpuD 3)).mem.readN 0x200120000000 8 = 3 ∧ (X86.runP (PR S2BRan.S4.ilen) n (cpuD 3)).mem.readN 0x200300001000 8 = 1 ∧
    (X86.runP (PR S2BRan.S4.ilen) n (cpuD 3)).mem.readN 0x200300001008 8 = 46 ∧ (X86.runP (PR S2BRan.S4.ilen) n (cpuD 3)).mem.readN 0x200300001010 8 = 0 ∧
    (X86.runP (PR S2BRan.S4.ilen) n (cpuD 3)).mem.readN 0x200300001018 8 = 0xA5A5A5A5A5A5A5A5 := by
  obtain ⟨n, ⟨-, h2, -⟩, hor, -, hB⟩ := wvc_ran S2BRan.S4.ilen_ok [92, 46] [] (by decide) (by decide) (by decide) 3 (by decide) (by decide) 1 (by decide) (by decide) (by decide) calledD3
  rw [encDot] at hor
  rcases hor with ⟨-, h4, h5, hc, -, -⟩ | ⟨hn, -⟩
  · exact ⟨n, h2, h4, h5, hc 0 (by decide), hc 1 (by decide), hc 2 (by decide), (hB 0 (by decide)).trans (by decide +kernel)⟩
  · exact absurd hn (by decide)

/-! ## 6. The program that was printed -/

/-- **What s4/EmitCares.lean prints as `chk` is the program of `wvc_ran`,** with the lengths that it prints by (its table is RanUp.lean's `S4.ilen`, the same text). -/
theorem wvc_prog : S3.lower3B true S2BRan.S4.ilen (lower2T Γw eTyW []).2 (lower2T Γw eTyW []).1 base = PR S2BRan.S4.ilen := rfl

end Brownfield.S2BRanE

#print axioms Brownfield.S2BRanE.size_bound
#print axioms Brownfield.S2BRanE.labs_short
#print axioms Brownfield.S2BRanE.wvc_ran
#print axioms Brownfield.S2BRanE.wvc_closed_fault
#print axioms Brownfield.S2BRanE.wvc_closed_done
#print axioms Brownfield.S2BRanE.wvc_prog
