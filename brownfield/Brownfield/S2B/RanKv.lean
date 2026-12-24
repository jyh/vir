/-
  Row 1135 (PREDICTIONS-CARES-COUNT-RAN): THE COUNT OF c-ares 1.11.0 (the first pass of `ares_create_query`, CVE-2016-5180), COMPILED WITHOUT BOUNDS CHECKS, AT THE DATA ADDRESSES WHERE s4/ RAN THE NAME WRITER, from the cells of the machine before the call to its cells after it. ON ITS PREMISES (a table of instruction lengths from 1 to 15; a name without a NUL, any bytes behind its NUL, at most 2^20 cells together; `cntL nm` below 2^31; a canonical return address; a machine at the call, `CalledK`), `kv_ran` names no store, no layout and no term but the program: the machine comes back with the status of a normal return, `cntL nm` in the answer cell, and the name's cells as they were.
  - Part 1: the code at a base of its own, and the premises on it (RanUp.lean's text for this program). Part 2: the machine at the call, and a store of ONE region. Part 3: `kv_ran`.
  - Part 4: the writer's machine at its call (RanUp.lean's `Called`), with `rip` at the count's code, is the count's machine at its call; one closed call, on CaresOwn.lean's machine.
  What it does NOT say: anything of a cell that is not the name's, the status cell or the answer cell (the count writes on the stack and in the environment); that the count's code and the writer's do not overlap (the model keeps code outside memory; `baseK` is 2 GiB above the writer's base, and no size is proved here);
  that s4/ ran this program (no byte of the count has run on a processor); the two passes on one machine (the caller's moves between them are a later row).
-/
import Brownfield.S2B.X86KvOut
import Brownfield.S2B.CaresOwn

namespace Brownfield.S2BRanK
open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB Brownfield.STU Brownfield.BB
open Brownfield.SL (NoZ)
open Brownfield.SU (bsR)
open Brownfield.CK (cntK)
open Brownfield.CR (cntL cntK_eq cnt_dot)
open Brownfield.S2BRan (envLo envTop env0 stkLo rsp0 fr regF regF_at layFr ffL Called)
open Brownfield.S2BRanE (ffL_at zero_at noZ_name bsR_name)
open Brownfield

/-! ## 1. The code -/

/-- Where the count's code stands: 2 GiB above the base of the writer's code, 2 GiB under the data. -/
def baseK : W := 0x200080000000

section
variable (ilen : X86.Op → Nat)

def CKr : S3.Ctx3 := S3.ctxOfU ilen (lower2T Γk eTyK []).2 (lower2T Γk eTyK []).1 baseK
def PKr : X86.Program := S3.lower3u ilen (lower2T Γk eTyK []).2 (lower2T Γk eTyK []).1 baseK

set_option maxRecDepth 200000 in
/-- 26 instructions stand in front of main; the rest by the bound of BytesBound.lean, which builds no list of instructions. -/
theorem size_bound : Nat.ble (15 * (S3.entryStub (S3.mainAddr (CKr ilen)) ++ S3.exitCode S3.stFault ++ S3.exitCode S3.stOvf ++ S3.exitCode S3.stRes).length
      + gszB (CKr ilen) (lower2T Γk eTyK []).1
      + ((lower2T Γk eTyK []).2.zipIdx.map fun p => gszB (CKr ilen) p.1.2).sum) (2 ^ 40) = true := by
  by_kernel

theorem bytesK_le (h : ∀ o, ilen o ≤ 15) : S3.bytes (CKr ilen) (S3.allCode (CKr ilen) (lower2T Γk eTyK []).2 (lower2T Γk eTyK []).1) ≤ 2 ^ 40 := by
  have hC : ∀ o, (CKr ilen).ilen o ≤ 15 := h
  refine Nat.le_trans (bytes_allCode_le hC _ _) (Nat.le_trans ?_ (Nat.le_of_ble_eq_true (size_bound ilen)))
  exact Nat.add_le_add_right (Nat.add_le_add_right (bytes_le_len hC _) _) _

theorem hcanonK (h : ∀ o, ilen o ≤ 15) : ∀ a i, (PKr ilen).at? a = some i → X86.canonical a = true := by
  intro a i hi
  have hm : (a, i) ∈ S3.asm (CKr ilen) baseK (S3.allCode (CKr ilen) (lower2T Γk eTyK []).2 (lower2T Γk eTyK []).1) := X86.at?_mem_at hi
  have hb0 : baseK.toNat = 0x200080000000 := by decide
  have hb := bytesK_le ilen h
  have := asm_at_le _ _ _ (by omega) hm
  exact canonical_of_lt (by omega)

/-- The entry stub's return point. -/
def stubK : W := baseK + BitVec.ofNat 64 (S3.bytes (CKr ilen) (S3.stubHead (CKr ilen)))

end

set_option maxRecDepth 200000 in
theorem need_main : Nat.ble (S3.needW (lower2T Γk eTyK []).1) 2048 = true := by by_kernel

set_option maxRecDepth 200000 in
theorem need_tbl : ((lower2T Γk eTyK []).2.all fun x => Nat.ble (S3.needW x.2) 2048) = true := by by_kernel

/-! ## 2. The machine at the call, and the store -/

/-- **The machine at the call of the count:** l in the cells of the name, the name's address and its number of cells in the first two argument cells, `rip` at the count's code. The other numbers are RanUp.lean's `Called`, which are run_sudo.c's and run_cares.c's. Nothing is asked of the third and fourth argument cells. -/
structure CalledK (l : List Nat) (ret0 : W) (s : X86.Cpu) : Prop where
  stopped : s.stopped = false
  rip : s.rip = 0x200080000000
  r14 : s.regs.get .r14 = 0x200120000000
  rbx : s.regs.get .rbx = 0x200130000000
  r12 : s.regs.get .r12 = 0x2001000FFFE0
  rsp : s.regs.get .rsp = 0x2001100FFFF8
  ret : s.mem.readN 0x2001100FFFF8 8 = ret0
  envLow : s.mem.readN 0x200130000010 8 = 0x200100000000
  stkLow : s.mem.readN 0x200130000018 8 = 0x200110000000
  arg0 : s.mem.readN 0x2001000FFFE0 8 = 0x200200001000
  arg1 : s.mem.readN 0x2001000FFFE8 8 = BitVec.ofNat 64 l.length
  cells : ∀ i : Nat, i < l.length → s.mem.readN (cellAddr 0x200200001000 (BitVec.ofNat 64 i)) 8 = BitVec.ofNat 64 (l.getD i 0)

/-- The store of the count: the name's region alone. -/
def stK (l : List Nat) : Store := regF fr l.length (ffL l)

theorem wfK {l : List Nat} (hl : 0 < l.length) : (stK l).WF := wf_region hl (regF_at _ _ _)

theorem plK {l : List Nat} (hl2 : l.length ≤ 2 ^ 20) : Placed (stK l) := placed_region (regF_at _ _ _) (by unfold fr; omega) (by unfold fr; omega)

theorem clK {l : List Nat} (hb : ∀ b ∈ l, b < 256) : CellsInR (stK l) := by
  refine cells_region (regF_at _ _ _) fun a _ => ?_
  have h : l.getD (a - fr).toNat 0 < 256 := by
    rw [List.getD_eq_getElem?_getD]
    cases h : l[(a - fr).toNat]? with
    | none => decide
    | some v => exact hb v (List.mem_of_getElem? h)
  have e : ffL l a = ((l.getD (a - fr).toNat 0 : Nat) : Int) := rfl
  rw [inRange, decide_eq_true_eq, e]
  omega

theorem lookK {l : List Nat} : (stK l).R.lookup fr = some l.length := region_lookup (regF_at _ _ _)

theorem invK {l : List Nat} {p : Int} {n : Nat} (h : (stK l).R.lookup p = some n) : p = fr ∧ n = l.length := region_inv (regF_at _ _ _) h

/-- **From the raw cells to the count's `DriverCall`:** two words of arguments, in the first two of the four argument cells of s4/'s layout. -/
theorem callKv {l : List Nat} {ret0 : W} {s : X86.Cpu} (hl : 0 < l.length) (hl2 : l.length ≤ 2 ^ 20) (hb : ∀ b ∈ l, b < 256) (stub : W) (h : CalledK l ret0 s) :
    S3.DriverCall (S2BRan.layU stub ret0 (VIRBridge.Live (stK l) scaleLay)) [scaleLay fr, BitVec.ofNat 64 l.length] (scaleMem (stK l)) s where
  stopped := h.stopped
  r14 := h.r14
  rbx := h.rbx
  r12 := h.r12
  rsp := h.rsp
  ret := h.ret
  cb16 := h.envLow
  cb24 := h.stkLow
  rep := by
    have hM := (loader_ok (wfK hl) (plK hl2) (clK hb)).2
    rintro a ⟨p, n, i, hp, hi, rfl⟩
    obtain ⟨rfl, rfl⟩ := invK hp
    obtain ⟨-, hH⟩ := Brownfield.S2BX.regionAt_cell (σf := Store.empty) (regF_at fr l.length (ffL l)) hi
    rw [union_empty] at hH
    rw [hM _ _ hp i hi _ hH, layFr, h.cells i hi]
    show _ = BitVec.ofInt 64 (((l.getD (fr + (i : Int) - fr).toNat 0 : Nat) : Int))
    rw [show (fr + (i : Int) - fr).toNat = i by omega, BitVec.ofInt_natCast]
  words := by
    intro j hj
    match j, hj with
    | 0, _ => rw [layFr]; exact h.arg0
    | 1, _ => exact h.arg1
    | n + 2, h => simp only [List.length_cons, List.length_nil] at h; omega
  hi := by show env0.toNat + 8 * 2 ≤ envTop.toNat; decide
  stk := by show stkLo.toNat + 16 ≤ rsp0.toNat; decide

/-! ## 3. The run -/

/-- The count's 32-bit answer in a 64-bit word. -/
theorem cnt_word (c : Nat) (h : c < 2 ^ 31) : (BitVec.ofNat 32 c).setWidth 64 = BitVec.ofNat 64 c := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- **`kv_ran`: THE COUNT OF c-ares 1.11.0, COMPILED WITHOUT BOUNDS CHECKS, CALLED AT s4/'s DATA ADDRESSES, ON EVERY NAME.** nm is any list of bytes without a NUL, r any bytes behind its NUL, at most 2^20 cells together; `cntL nm`, the number of cells that the library allots for the name, is below 2^31; `ilen` is any table of lengths from 1 to 15; the machine is at the call (`CalledK`).
Then the machine comes back to its caller (not stopped, at the return address, the stack pointer one word above where it was) with the status of a normal return and `cntL nm` in the answer cell, and every cell of the name holds what it held. Nothing is said of any other cell. -/
theorem kv_ran {ilen : X86.Op → Nat} (hlen : ∀ o, 1 ≤ ilen o ∧ ilen o ≤ 15) (nm r : List Nat) (h0 : ∀ b ∈ nm, b ≠ 0 ∧ b < 256) (hr : ∀ b ∈ r, b < 256)
    (hl2 : (nm ++ 0 :: r).length ≤ 2 ^ 20) (hK : cntL nm < 2 ^ 31)
    {ret0 : W} (hret : X86.canonical ret0 = true) {s : X86.Cpu} (h : CalledK (nm ++ 0 :: r) ret0 s) :
    ∃ n, (X86.runP (PKr ilen) n s).stopped = false ∧ (X86.runP (PKr ilen) n s).rip = ret0 ∧ (X86.runP (PKr ilen) n s).regs.get .rsp = 0x200110100000 ∧
      (X86.runP (PKr ilen) n s).mem.readN 0x200130000000 8 = 0 ∧
      (X86.runP (PKr ilen) n s).mem.readN 0x200120000000 8 = BitVec.ofNat 64 (cntL nm) ∧
      ∀ i : Nat, i < (nm ++ 0 :: r).length → (X86.runP (PKr ilen) n s).mem.readN (cellAddr 0x200200001000 (BitVec.ofNat 64 i)) 8 = BitVec.ofNat 64 ((nm ++ 0 :: r).getD i 0) := by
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
  have hw := wfK hl
  have hpl := plK hl2
  have hcl := clK hb
  have hlo : ∀ p n, (stK (nm ++ 0 :: r)).R.lookup p = some n → fr ≤ p := fun p n hp => by
    obtain ⟨rfl, -⟩ := invK hp
    exact Int.le_refl _
  have hbytes := bytesK_le ilen fun o => (hlen o).2
  have hzL : (nm.length : Int) < ((nm ++ 0 :: r).length : Int) := by omega
  have hck : cntK fr (ffL (nm ++ 0 :: r)) (nm.length : Int) = cntL nm := by rw [cntK_eq, hbs]
  obtain ⟨σ', n, ws, m', hR, hv, hfr⟩ := Brownfield.S2BX.cares_count_x86_out_reaches fr (nm.length : Int) (nm ++ 0 :: r).length (ffL (nm ++ 0 :: r)) (by omega) hzL (zero_at nm r) (noZ_name nm r h0)
    (by rw [hck]; exact hK)
    (stK (nm ++ 0 :: r)) Store.empty (regF_at _ _ _) (disj_empty _) (by rw [union_empty]; exact hw) (by rw [union_empty]; exact hpl) (by rw [union_empty]; exact hcl)
    (by rw [union_empty]; exact lookK)
    (ilen := ilen) (base := baseK) (C := CKr ilen) (p := PKr ilen) (Ly := S2BRan.layU (stubK ilen) ret0 (VIRBridge.Live (stK (nm ++ 0 :: r)) scaleLay)) rfl rfl (fun o => (hlen o).1)
    (Nat.lt_of_le_of_lt hbytes (by decide)) (Nat.le_of_ble_eq_true need_main) (fun x hx => Nat.le_of_ble_eq_true (List.all_eq_true.1 need_tbl x hx))
    (S2BRan.layU_ok hw hpl hcl hlo) (hcanonK ilen fun o => (hlen o).2) hret rfl (cpu := s) (by rw [union_empty]; exact callKv hl hl2 hb _ h) h.rip (by rw [union_empty]; exact fun _ h => h)
    (by show 8 * 20 ≤ env0.toNat - envLo.toNat; decide) (by show 16 * (1 + 2) + 8 ≤ rsp0.toNat + 8 - stkLo.toNat; decide)
  rw [hck] at hv
  simp only [S3.R3] at hR
  obtain ⟨⟨r1, r2, r3, r4⟩, -, -, hW⟩ := hR
  have hv' : VIRC.B.VRel (lower2T Γk eTyK []).2 scaleLay σ' (Ty.base (BTy.bits .w32)) (Val.const (.bits .w32 (BitVec.ofNat 32 (cntL nm)))) ws := hv
  have hws : ws = [(BitVec.ofNat 32 (cntL nm)).setWidth 64] := by
    cases hv' with
    | bits => rfl
  subst hws
  rw [layFr] at hfr
  refine ⟨n, r1, r2, r3, r4, ?_, fun i hi => ?_⟩
  · exact Eq.trans (hW 0 (show 0 < 1 by decide)) (cnt_word (cntL nm) hK)
  · rw [hfr i hi, ffL_at, BitVec.ofInt_natCast]

/-! ## 4. The writer's machine at its call, and one closed call -/

/-- **The writer's machine at its call, with `rip` at the count's code, is the count's machine at its call.** The count's two arguments are the writer's first two. -/
theorem calledK_of {l : List Nat} {Lu : Nat} {ret0 : W} {s : X86.Cpu} (h : Called l Lu ret0 s) : CalledK l ret0 { s with rip := baseK } where
  stopped := h.stopped
  rip := rfl
  r14 := h.r14
  rbx := h.rbx
  r12 := h.r12
  rsp := h.rsp
  ret := h.ret
  envLow := h.envLow
  stkLow := h.stkLow
  arg0 := h.arg0
  arg1 := h.arg1
  cells := h.cells

/-- CaresOwn.lean's machine for `\.` (a pattern in the status cell, the name's three cells 92, 46, 0), with `rip` at the count's code. -/
def cpuK : X86.Cpu := { Brownfield.S2BRanS.cpuO with rip := baseK }

theorem calledK : CalledK ([92, 46] ++ 0 :: []) 0x500000 cpuK := calledK_of Brownfield.S2BRanS.calledO

/-- **The count of `\.` on the machine `cpuK`.** Before the call the status cell holds a pattern and the answer cell 0. The machine is back at its caller with the status of a normal return and the answer 2, which is the size of the buffer on the writer's machine `cpuO` (its fourth argument cell); the name's cells hold 92, 46, 0. -/
theorem kv_ran_closed : (cpuK.mem.readN 0x200130000000 8 = 0xA5A5A5A5A5A5A5A5 ∧ cpuK.mem.readN 0x200120000000 8 = 0 ∧ cpuK.mem.readN 0x2001000FFFF8 8 = 2) ∧
    ∃ n, (X86.runP (PKr S2BRan.S4.ilen) n cpuK).stopped = false ∧ (X86.runP (PKr S2BRan.S4.ilen) n cpuK).rip = 0x500000 ∧
      (X86.runP (PKr S2BRan.S4.ilen) n cpuK).mem.readN 0x200130000000 8 = 0 ∧ (X86.runP (PKr S2BRan.S4.ilen) n cpuK).mem.readN 0x200120000000 8 = 2 ∧
      (X86.runP (PKr S2BRan.S4.ilen) n cpuK).mem.readN 0x200200001000 8 = 92 ∧ (X86.runP (PKr S2BRan.S4.ilen) n cpuK).mem.readN 0x200200001008 8 = 46 ∧
      (X86.runP (PKr S2BRan.S4.ilen) n cpuK).mem.readN 0x200200001010 8 = 0 := by
  obtain ⟨n, a1, a2, -, a4, a5, a6⟩ := kv_ran S2BRan.S4.ilen_ok [92, 46] [] (by decide) (by decide) (by decide) (by rw [cnt_dot]; decide) (by decide) calledK
  rw [cnt_dot] at a5
  exact ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel⟩, n, a1, a2, a4, a5, a6 0 (by decide), a6 1 (by decide), a6 2 (by decide)⟩

end Brownfield.S2BRanK

#print axioms Brownfield.S2BRanK.callKv
#print axioms Brownfield.S2BRanK.kv_ran
#print axioms Brownfield.S2BRanK.calledK_of
#print axioms Brownfield.S2BRanK.kv_ran_closed
