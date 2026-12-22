/-
  row 1072 (PREDICTIONS-S4-SUDO-RAN): THE CODE OF THE OLD LOOP OF sudo 1.9.5p1 AT THE ADDRESSES WHERE s4/ RAN IT, from the cells of the machine before the call to its cells after it. `p1_ran` names no store, no layout and no term but the program.
  - Part 1: the premises on the code of `p1_x86_any_out_reaches`, for every `size`, every k and every table of lengths from 1 to 15.
  - Part 2: run_sudo.c's layout. The text from `envLo` to `layU_ok` is copied by a script from s4/SudoStart.lean (row 990), which is a script file and cannot be imported.
  - Part 3: a store with any two regions. Part 4: the machine as run_sudo.c has it at the call (`Called`), and what follows for the store. Part 5: `p1_ran`. Part 6: s4/EmitSudo.lean's table of lengths, copied the same way, is such a table; the call on an input that hits the bug, and a machine that is so.
-/
import Brownfield.S2B.X86UpAny
import Brownfield.S2B.BytesBound
import Brownfield.S2B.StoreUnion

namespace Brownfield.S2BRan
open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB Brownfield.STU Brownfield.BB
open Brownfield.SU (put vT bsN bsR byt)
open Brownfield.SP1 (p1Out)
open Brownfield

/-! ## 1. The code -/

/-- Where run_sudo.c puts the program. -/
def base : W := 0x200000000000

section
variable (ilen : X86.Op → Nat) (size k : Int)

def CR : S3.Ctx3 := S3.ctxOfU ilen (lower2T Γp (eTyUp size k) []).2 (lower2T Γp (eTyUp size k) []).1 base
def PR : X86.Program := S3.lower3u ilen (lower2T Γp (eTyUp size k) []).2 (lower2T Γp (eTyUp size k) []).1 base

set_option maxRecDepth 200000 in
/-- 26 instructions stand in front of main; the rest by the bound of BytesBound.lean, which builds no list of instructions. -/
theorem size_bound : Nat.ble (15 * (S3.entryStub (S3.mainAddr (CR ilen size k)) ++ S3.exitCode S3.stFault ++ S3.exitCode S3.stOvf ++ S3.exitCode S3.stRes).length
      + gszB (CR ilen size k) (lower2T Γp (eTyUp size k) []).1
      + ((lower2T Γp (eTyUp size k) []).2.zipIdx.map fun p => gszB (CR ilen size k) p.1.2).sum) (2 ^ 40) = true := by
  by_kernel

theorem bytesR_le (h : ∀ o, ilen o ≤ 15) : S3.bytes (CR ilen size k) (S3.allCode (CR ilen size k) (lower2T Γp (eTyUp size k) []).2 (lower2T Γp (eTyUp size k) []).1) ≤ 2 ^ 40 := by
  have hC : ∀ o, (CR ilen size k).ilen o ≤ 15 := h
  refine Nat.le_trans (bytes_allCode_le hC _ _) (Nat.le_trans ?_ (Nat.le_of_ble_eq_true (size_bound ilen size k)))
  exact Nat.add_le_add_right (Nat.add_le_add_right (bytes_le_len hC _) _) _

theorem hcanonR (h : ∀ o, ilen o ≤ 15) : ∀ a i, (PR ilen size k).at? a = some i → X86.canonical a = true := by
  intro a i hi
  have hm : (a, i) ∈ S3.asm (CR ilen size k) base (S3.allCode (CR ilen size k) (lower2T Γp (eTyUp size k) []).2 (lower2T Γp (eTyUp size k) []).1) := X86.at?_mem_at hi
  have hb0 : base.toNat = 0x200000000000 := by decide
  have hb := bytesR_le ilen size k h
  have := asm_at_le _ _ _ (by omega) hm
  exact canonical_of_lt (by omega)

set_option maxRecDepth 200000 in
theorem need_main : Nat.ble (S3.needW (lower2T Γp (eTyUp size k) []).1) 2048 = true := by by_kernel

set_option maxRecDepth 200000 in
theorem need_tbl : ((lower2T Γp (eTyUp size k) []).2.all fun x => Nat.ble (S3.needW x.2) 2048) = true := by by_kernel

/-- The entry stub's return point. -/
def stubR : W := base + BitVec.ofNat 64 (S3.bytes (CR ilen size k) (S3.stubHead (CR ilen size k)))

end

/-! ## 2. The layout: s4/SudoStart.lean's text -/

def envLo : W := 0x200100000000
def envTop : W := 0x200100100000
def env0 : W := 0x2001000FFFE0
def stkLo : W := 0x200110000000
def rsp0 : W := 0x2001100FFFF8
def buf : W := 0x200120000000
def cb : W := 0x200130000000
/-- The arguments' capability: their region's base in cells. -/
def fr : Int := 0x40040000200
/-- user_args' capability. -/
def ua : Int := 0x40060000200

/-- The start state's layout: ENV and STACK 1 MiB each, the result buffer one page; `live` is the theorems' `Live (σ ⊎ σf) scaleLay`. -/
def layU (stubRet ret0 : W) (live : W → Prop) : S3.Lay3 where
  envLo := envLo
  envTop := envTop
  env0 := env0
  stkLo := stkLo
  rsp0 := rsp0
  ret0 := ret0
  buf := buf
  bufN := 2048
  cb := cb
  stubRet := stubRet
  live := live

/-! ## The layout premise (addendum 1 of the predictions) -/

theorem region_bd {b a : W} {n : Nat} (hn : b.toNat + n ≤ 2 ^ 64) (h : X86.Region b n a) :
    b.toNat ≤ a.toNat ∧ a.toNat < b.toNat + n := by
  obtain ⟨i, hi, rfl⟩ := h
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  have := b.isLt
  omega

/-- A live byte lies at or above the first region's first byte, and below 2 ^ 63. -/
theorem live_bd {σ : Store} (hpl : Placed σ) (hlo : ∀ p n, σ.R.lookup p = some n → fr ≤ p) {stubRet ret0 : W} {a : W}
    (h : S3.inLive (layU stubRet ret0 (VIRBridge.Live σ scaleLay)) a) : 8 * 0x40040000200 ≤ a.toNat ∧ a.toNat < 2 ^ 63 := by
  obtain ⟨c, ⟨q, n, i, hq, hi, rfl⟩, hc⟩ := h
  obtain ⟨h0, h1⟩ := hpl q n hq
  have h2 := hlo q n hq
  have hfr : fr = 0x40040000200 := rfl
  have hs : (scaleLay q).toNat = (8 * q).toNat := scaleLay_toNat h0 (by omega)
  have h8 : (((8 * q).toNat : Nat) : Int) = 8 * q := Int.toNat_of_nonneg (by omega)
  have hca : (cellAddr (scaleLay q) (BitVec.ofNat 64 i)).toNat = (8 * q).toNat + 8 * i := by
    rw [cellAddr_toNat _ _ (by rw [hs]; omega), hs]
  have := region_bd (by rw [hca]; omega) hc
  omega

/-- **The layout premise holds at run_sudo.c's addresses**, for every store whose regions are placed, well formed, hold in-range cells and
    start at or after the arguments' capability. -/
theorem layU_ok {σ : Store} (hw : σ.WF) (hpl : Placed σ) (hc : CellsInR σ) (hlo : ∀ p n, σ.R.lookup p = some n → fr ≤ p)
    {stubRet ret0 : W} : (layU stubRet ret0 (VIRBridge.Live σ scaleLay)).Ok := by
  have e1 : (layU stubRet ret0 (VIRBridge.Live σ scaleLay)).envLo.toNat = 0x200100000000 := by show envLo.toNat = _; decide
  have e2 : (layU stubRet ret0 (VIRBridge.Live σ scaleLay)).envTop.toNat = 0x200100100000 := by show envTop.toNat = _; decide
  have e3 : (layU stubRet ret0 (VIRBridge.Live σ scaleLay)).env0.toNat = 0x2001000FFFE0 := by show env0.toNat = _; decide
  have e4 : (layU stubRet ret0 (VIRBridge.Live σ scaleLay)).stkLo.toNat = 0x200110000000 := by show stkLo.toNat = _; decide
  have e5 : (layU stubRet ret0 (VIRBridge.Live σ scaleLay)).rsp0.toNat = 0x2001100FFFF8 := by show rsp0.toNat = _; decide
  have e6 : (layU stubRet ret0 (VIRBridge.Live σ scaleLay)).buf.toNat = 0x200120000000 := by show buf.toNat = _; decide
  have e7 : (layU stubRet ret0 (VIRBridge.Live σ scaleLay)).bufN = 2048 := rfl
  have e8 : (layU stubRet ret0 (VIRBridge.Live σ scaleLay)).cb.toNat = 0x200130000000 := by show cb.toNat = _; decide
  have bB : ∀ a, S3.inBuf (layU stubRet ret0 (VIRBridge.Live σ scaleLay)) a →
      0x200120000000 ≤ a.toNat ∧ a.toNat < 0x200120000000 + 8 * 2048 := fun a h => by
    have := region_bd (by omega) h; omega
  have bC : ∀ a, S3.inCb (layU stubRet ret0 (VIRBridge.Live σ scaleLay)) a →
      0x200130000000 ≤ a.toNat ∧ a.toNat < 0x200130000000 + 32 := fun a h => by
    have := region_bd (by omega) h; omega
  have bL : ∀ a, S3.inLive (layU stubRet ret0 (VIRBridge.Live σ scaleLay)) a → 8 * 0x40040000200 ≤ a.toNat ∧ a.toNat < 2 ^ 63 :=
    fun a h => live_bd hpl hlo h
  have bE : ∀ a, S3.inEnv (layU stubRet ret0 (VIRBridge.Live σ scaleLay)) a →
      0x200100000000 ≤ a.toNat ∧ a.toNat < 0x200100100000 := fun a h => by
    obtain ⟨h1, h2⟩ := h; omega
  have bS : ∀ a, S3.inStk (layU stubRet ret0 (VIRBridge.Live σ scaleLay)) a →
      0x200110000000 ≤ a.toNat ∧ a.toNat < 0x2001100FFFF8 + 8 := fun a h => by
    obtain ⟨h1, h2⟩ := h; omega
  exact {
    env_nowrap := by omega
    stk_nowrap := by omega
    stk_lo_le := by omega
    env0_le_top := by omega
    envlo_le_env0 := by omega
    buf_nowrap := by omega
    cb_nowrap := by omega
    env_stk := fun a h h' => by have := bE a h; have := bS a h'; omega
    env_buf := fun a h h' => by have := bE a h; have := bB a h'; omega
    env_cb := fun a h h' => by have := bE a h; have := bC a h'; omega
    env_live := fun a h h' => by have := bE a h; have := bL a h'; omega
    stk_buf := fun a h h' => by have := bS a h; have := bB a h'; omega
    stk_cb := fun a h h' => by have := bS a h; have := bC a h'; omega
    stk_live := fun a h h' => by have := bS a h; have := bL a h'; omega
    buf_cb := fun a h h' => by have := bB a h; have := bC a h'; omega
    buf_live := fun a h h' => by have := bB a h; have := bL a h'; omega
    cb_live := fun a h h' => by have := bC a h; have := bL a h'; omega
    live_sep := VIRBridge.sep_of_layout (loader_ok hw hpl hc).1 }

/-! ## 3. A store with two regions -/

def cellsF (p : Int) (f : Int → Int) : Nat → Finmap (fun _ : Int => Int)
  | 0 => ∅
  | n + 1 => Finmap.insert (p + (n : Int)) (f (p + (n : Int))) (cellsF p f n)

theorem cellsF_lookup (p : Int) (f : Int → Int) (a : Int) : ∀ n : Nat, (cellsF p f n).lookup a = if Store.InRegion a p n then some (f a) else none
  | 0 => by
    rw [if_neg (by unfold Store.InRegion; omega)]
    exact Finmap.lookup_empty a
  | n + 1 => by
    show (Finmap.insert (p + (n : Int)) (f (p + (n : Int))) (cellsF p f n)).lookup a = _
    by_cases h : a = p + (n : Int)
    · subst h
      rw [Finmap.lookup_insert, if_pos (by unfold Store.InRegion; omega)]
    · rw [Finmap.lookup_insert_of_ne _ h, cellsF_lookup p f a n]
      by_cases hi : Store.InRegion a p n
      · rw [if_pos hi, if_pos (by unfold Store.InRegion at hi ⊢; omega)]
      · rw [if_neg hi, if_neg (by unfold Store.InRegion at hi ⊢; omega)]

def regF (p : Int) (n : Nat) (f : Int → Int) : Store := ⟨cellsF p f n, Finmap.singleton (β := fun _ : Int => Nat) p n⟩

theorem regF_at (p : Int) (n : Nat) (f : Int → Int) : RegionAt p n f (regF p n f) := ⟨rfl, fun a => cellsF_lookup p f a n⟩

/-! ## 4. The machine at the call -/

/-- **The machine as run_sudo.c has it when it calls the code:** l in the cells of `from`, `user_args` of Lu cells, whatever they hold. The numbers are the C file's. -/
structure Called (l : List Nat) (Lu : Nat) (ret0 : W) (s : X86.Cpu) : Prop where
  stopped : s.stopped = false
  rip : s.rip = 0x200000000000
  r14 : s.regs.get .r14 = 0x200120000000
  rbx : s.regs.get .rbx = 0x200130000000
  r12 : s.regs.get .r12 = 0x2001000FFFE0
  rsp : s.regs.get .rsp = 0x2001100FFFF8
  ret : s.mem.readN 0x2001100FFFF8 8 = ret0
  envLow : s.mem.readN 0x200130000010 8 = 0x200100000000
  stkLow : s.mem.readN 0x200130000018 8 = 0x200110000000
  arg0 : s.mem.readN 0x2001000FFFE0 8 = 0x200200001000
  arg1 : s.mem.readN 0x2001000FFFE8 8 = BitVec.ofNat 64 l.length
  arg2 : s.mem.readN 0x2001000FFFF0 8 = 0x200300001000
  arg3 : s.mem.readN 0x2001000FFFF8 8 = BitVec.ofNat 64 Lu
  cells : ∀ i : Nat, i < l.length → s.mem.readN (cellAddr 0x200200001000 (BitVec.ofNat 64 i)) 8 = BitVec.ofNat 64 (l.getD i 0)

theorem layFr : scaleLay fr = 0x200200001000 := by decide
theorem layUa : scaleLay ua = 0x200300001000 := by decide

/-- The two regions' contents: l, and whatever the machine has in `user_args`. -/
def ffL (l : List Nat) (a : Int) : Int := ((l.getD (a - fr).toNat 0 : Nat) : Int)
def fuS (s : X86.Cpu) (a : Int) : Int := (s.mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 (a - ua).toNat)) 8).toInt

def stR (l : List Nat) (Lu : Nat) (s : X86.Cpu) : Store := regF fr l.length (ffL l) ⊎ regF ua Lu (fuS s)

theorem bsN_drop (l : List Nat) (hb : ∀ b ∈ l, b < 256) : ∀ (n j : Nat), j + n = l.length → bsN fr (ffL l) n (j : Int) = l.drop j
  | 0, j, h => by rw [List.drop_eq_nil_of_le (by omega)]; rfl
  | n + 1, j, h => by
    have hj : j < l.length := by omega
    have hg : l.getD j 0 = l[j] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
    have hv : byt fr (ffL l) (j : Int) = l[j] := by
      have hlt := hb _ (List.getElem_mem hj)
      show (BitVec.ofInt 8 (((l.getD (fr + (j : Int) - fr).toNat 0 : Nat) : Int))).toNat = _
      rw [show (fr + (j : Int) - fr).toNat = j by omega, hg, BitVec.ofInt_natCast, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt hlt
    show byt fr (ffL l) (j : Int) :: bsN fr (ffL l) n ((j : Int) + 1) = _
    rw [hv, show ((j : Int) + 1) = ((j + 1 : Nat) : Int) by omega, bsN_drop l hb n (j + 1) (by omega), List.drop_eq_getElem_cons hj]

theorem bsR_ffL (l : List Nat) (hb : ∀ b ∈ l, b < 256) : bsR fr (ffL l) l.length 0 = l := by
  have h := bsN_drop l hb l.length 0 (by omega)
  show bsN fr (ffL l) ((l.length : Int) - 0).toNat 0 = l
  rw [show ((l.length : Int) - 0).toNat = l.length by omega]
  exact h

section
variable {l : List Nat} {Lu : Nat} {ret0 : W} {s : X86.Cpu} (hl : 0 < l.length) (hl2 : l.length ≤ 2 ^ 20) (hu : 0 < Lu) (hu2 : Lu ≤ 2 ^ 20)
include hl hl2 hu hu2

theorem apR : Apart (regF fr l.length (ffL l)) (regF ua Lu (fuS s)) := apart_region (regF_at _ _ _) (regF_at _ _ _) (Or.inl (by unfold fr ua; omega))
theorem wfR : (stR l Lu s).WF := wf_union (wf_region hl (regF_at _ _ _)) (wf_region hu (regF_at _ _ _)) (apR hl hl2 hu hu2)
theorem sepR : (RegionAt fr l.length (ffL l) ∗ RegionAt ua Lu (fuS s)) (stR l Lu s) :=
  sep_union (disj_of_apart (wf_region hl (regF_at _ _ _)) (wf_region hu (regF_at _ _ _)) (apR hl hl2 hu hu2)) (regF_at _ _ _) (regF_at _ _ _)
theorem plR : Placed (stR l Lu s) :=
  placed_union (placed_region (regF_at _ _ _) (by unfold fr; omega) (by unfold fr; omega)) (placed_region (regF_at _ _ _) (by unfold ua; omega) (by unfold ua; omega))
theorem clR (hb : ∀ b ∈ l, b < 256) : CellsInR (stR l Lu s) := by
  refine cells_union (cells_region (regF_at _ _ _) fun a _ => ?_) (cells_region (regF_at _ _ _) fun a _ => ?_)
  · have h : l.getD (a - fr).toNat 0 < 256 := by
      rw [List.getD_eq_getElem?_getD]
      cases h : l[(a - fr).toNat]? with
      | none => decide
      | some v => exact hb v (List.mem_of_getElem? h)
    have e : ffL l a = ((l.getD (a - fr).toNat 0 : Nat) : Int) := rfl
    rw [inRange, decide_eq_true_eq, e]
    omega
  · have h1 := BitVec.le_toInt (s.mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 (a - ua).toNat)) 8)
    have h2 := BitVec.toInt_lt (x := s.mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 (a - ua).toNat)) 8)
    have e : fuS s a = (s.mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 (a - ua).toNat)) 8).toInt := rfl
    rw [inRange, decide_eq_true_eq, e]
    exact ⟨h1, h2⟩
theorem lookFr : (stR l Lu s).R.lookup fr = some l.length := lookupR_left (region_lookup (regF_at _ _ _))
theorem lookUa : (stR l Lu s).R.lookup ua = some Lu :=
  lookupR_right (wf_region hl (regF_at _ _ _)) (wf_region hu (regF_at _ _ _)) (apR hl hl2 hu hu2) (region_lookup (regF_at _ _ _))
theorem inv {p : Int} {n : Nat} (h : (stR l Lu s).R.lookup p = some n) : (p = fr ∧ n = l.length) ∨ (p = ua ∧ n = Lu) := by
  have h' : (regF fr l.length (ffL l) ⊎ regF ua Lu (fuS s)).R.lookup p = some n := h
  rcases lookupU h' with h1 | h1
  · exact Or.inl (region_inv (regF_at _ _ _) h1)
  · exact Or.inr (region_inv (regF_at _ _ _) h1)

/-- **From the raw cells to the theorems' `DriverCall`.** -/
theorem callR (hb : ∀ b ∈ l, b < 256) (stub : W) (h : Called l Lu ret0 s) :
    S3.DriverCall (layU stub ret0 (VIRBridge.Live (stR l Lu s) scaleLay)) [scaleLay fr, BitVec.ofNat 64 l.length, scaleLay ua, BitVec.ofNat 64 Lu] (scaleMem (stR l Lu s)) s where
  stopped := h.stopped
  r14 := h.r14
  rbx := h.rbx
  r12 := h.r12
  rsp := h.rsp
  ret := h.ret
  cb16 := h.envLow
  cb24 := h.stkLow
  rep := by
    have hM := (loader_ok (wfR (s := s) hl hl2 hu hu2) (plR hl hl2 hu hu2) (clR hl hl2 hu hu2 hb)).2
    have hS := sepR (s := s) hl hl2 hu hu2
    rintro a ⟨p, n, i, hp, hi, rfl⟩
    rcases inv hl hl2 hu hu2 hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨-, hH⟩ := S3.B.G.regionAt_right_cell (σf := Store.empty) (sep_comm hS) hi
      rw [union_empty] at hH
      rw [hM _ _ hp i hi _ hH, layFr, h.cells i hi]
      show _ = BitVec.ofInt 64 (((l.getD (fr + (i : Int) - fr).toNat 0 : Nat) : Int))
      rw [show (fr + (i : Int) - fr).toNat = i by omega, BitVec.ofInt_natCast]
    · obtain ⟨-, hH⟩ := S3.B.G.regionAt_right_cell (σf := Store.empty) hS hi
      rw [union_empty] at hH
      rw [hM _ _ hp i hi _ hH, layUa]
      show _ = BitVec.ofInt 64 ((s.mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 (ua + (i : Int) - ua).toNat)) 8).toInt)
      rw [show (ua + (i : Int) - ua).toNat = i by omega, BitVec.ofInt_toInt]
  words := by
    intro j hj
    match j, hj with
    | 0, _ => rw [layFr]; exact h.arg0
    | 1, _ => exact h.arg1
    | 2, _ => rw [layUa]; exact h.arg2
    | 3, _ => exact h.arg3
    | n + 4, h => simp only [List.length_cons, List.length_nil] at h; omega
  hi := by show env0.toNat + 8 * 4 ≤ envTop.toNat; decide
  stk := by show stkLo.toNat + 16 ≤ rsp0.toNat; decide

end

/-! ## 5. The run -/

/-- **`p1_ran`: THE CODE OF THE OLD LOOP, CALLED AS s4/ CALLED IT.** l is any list of bytes, `size` and k any numbers of the signed 64-bit range, k not 0, and `ilen` any table of lengths from 1 to 15. Where one pass over l has a text S for k arguments, and `user_args` has room for it, the machine comes back to its caller with the
status of a normal return and the answer 1, 0 (`user_args`, at offset 0); S is in `user_args` with its last byte made a NUL, the cells behind it are as they were, and l is still in `from`. S is what the VULNERABLE loop writes, the right text or not. -/
theorem p1_ran {ilen : X86.Op → Nat} (hlen : ∀ o, 1 ≤ ilen o ∧ ilen o ≤ 15) (size k : Int) (hszR : inRange size = true) (hkR : inRange k = true) (hk : (BitVec.ofInt 64 k).toNat ≠ 0)
    (l : List Nat) (hb : ∀ b ∈ l, b < 256) (hl2 : l.length ≤ 2 ^ 20) (Lu : Nat) (hu2 : Lu ≤ 2 ^ 20) (S : List Nat) (hS : p1Out l (BitVec.ofInt 64 k).toNat = some S) (hL : S.length ≤ Lu)
    {ret0 : W} (hret : X86.canonical ret0 = true) {s : X86.Cpu} (h : Called l Lu ret0 s) :
    ∃ n, (X86.runP (PR ilen size k) n s).stopped = false ∧ (X86.runP (PR ilen size k) n s).rip = ret0 ∧ (X86.runP (PR ilen size k) n s).regs.get .rsp = 0x200110100000 ∧
      (X86.runP (PR ilen size k) n s).mem.readN 0x200130000000 8 = 0 ∧
      (X86.runP (PR ilen size k) n s).mem.readN 0x200120000000 8 = 1 ∧ (X86.runP (PR ilen size k) n s).mem.readN 0x200120000008 8 = 0 ∧
      (∀ i : Nat, i < S.length → (X86.runP (PR ilen size k) n s).mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 i)) 8 = BitVec.ofNat 64 ((S.dropLast ++ [0]).getD i 0)) ∧
      (∀ i : Nat, S.length ≤ i → i < Lu → (X86.runP (PR ilen size k) n s).mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 i)) 8 = s.mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 i)) 8) ∧
      ∀ i : Nat, i < l.length → (X86.runP (PR ilen size k) n s).mem.readN (cellAddr 0x200200001000 (BitVec.ofNat 64 i)) 8 = BitVec.ofNat 64 (l.getD i 0) := by
  have hc := Brownfield.SP1.p1Out_count _ _ _ hS
  have hSp : 0 < S.length := by omega
  have hl : 0 < l.length := by
    have := List.count_le_length (a := 0) (l := l)
    omega
  have hu : 0 < Lu := by omega
  have hw := wfR (s := s) hl hl2 hu hu2
  have hpl := plR (s := s) hl hl2 hu hu2
  have hcl := clR (s := s) hl hl2 hu hu2 hb
  have hlo : ∀ p n, (stR l Lu s).R.lookup p = some n → fr ≤ p := fun p n hp => by
    rcases inv hl hl2 hu hu2 hp with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact Int.le_refl _
    · unfold fr ua; omega
  have hbytes := bytesR_le ilen size k fun o => (hlen o).2
  obtain ⟨σ', n, ws, m', hR, hv, hua, hfr⟩ := Brownfield.S2BXU.p1_x86_any_out_reaches ua fr size k Lu l.length (fuS s) (ffL l) S hszR hkR hk (by rw [bsR_ffL l hb]; exact hS) hL
    (stR l Lu s) Store.empty (sepR hl hl2 hu hu2) (disj_empty _) (by rw [union_empty]; exact hw) (by rw [union_empty]; exact hpl) (by rw [union_empty]; exact hcl)
    (by rw [union_empty]; exact lookFr hl hl2 hu hu2) (by rw [union_empty]; exact lookUa hl hl2 hu hu2)
    (ilen := ilen) (base := base) (C := CR ilen size k) (p := PR ilen size k) (Ly := layU (stubR ilen size k) ret0 (VIRBridge.Live (stR l Lu s) scaleLay)) rfl rfl (fun o => (hlen o).1)
    (Nat.lt_of_le_of_lt hbytes (by decide)) (Nat.le_of_ble_eq_true (need_main size k)) (fun x hx => Nat.le_of_ble_eq_true (List.all_eq_true.1 (need_tbl size k) x hx))
    (layU_ok hw hpl hcl hlo) (hcanonR ilen size k fun o => (hlen o).2) hret rfl (cpu := s) (by rw [union_empty]; exact callR hl hl2 hu hu2 hb _ h) h.rip (by rw [union_empty]; exact fun _ h => h)
    (by show 8 * 50 ≤ env0.toNat - envLo.toNat; decide) (by show 16 * (1 + 2) + 8 ≤ rsp0.toNat + 8 - stkLo.toNat; decide)
  simp only [S3.R3] at hR
  obtain ⟨⟨r1, r2, r3, r4⟩, -, -, hW⟩ := hR
  have hv' : VIRC.B.VRel (lower2T Γp (eTyUp size k) []).2 scaleLay σ' (Ty.prod (Ty.base BTy.bool) (Ty.base BTy.int)) (Val.pair (Val.const (.bool true)) (Val.const (.int 0))) ws := hv
  have hws : ws = [1, 0] := by
    cases hv' with
    | pair h1 h2 => cases h1; cases h2; rfl
  subst hws
  rw [layUa] at hua
  rw [layFr] at hfr
  have hd : (S.dropLast ++ [0]).length = S.length := by rw [List.length_append, List.length_dropLast, List.length_singleton]; omega
  refine ⟨n, r1, r2, r3, r4, ?_, ?_, fun i hi => ?_, fun i h1 h2 => ?_, fun i hi => ?_⟩
  · exact hW 0 (by decide)
  · exact hW 1 (by decide)
  · rw [hua i (by omega)]
    show BitVec.ofInt 64 (if ua ≤ ua + (i : Int) ∧ ua + (i : Int) < ua + ((S.dropLast ++ [0]).length : Int) then (((S.dropLast ++ [0]).getD (ua + (i : Int) - ua).toNat 0 : Nat) : Int) else _) = _
    rw [if_pos ⟨by omega, by omega⟩, show (ua + (i : Int) - ua).toNat = i by omega, BitVec.ofInt_natCast]
  · rw [hua i h2]
    show BitVec.ofInt 64 (if ua ≤ ua + (i : Int) ∧ ua + (i : Int) < ua + ((S.dropLast ++ [0]).length : Int) then _ else (s.mem.readN (cellAddr 0x200300001000 (BitVec.ofNat 64 (ua + (i : Int) - ua).toNat)) 8).toInt) = _
    rw [if_neg (by omega), show (ua + (i : Int) - ua).toNat = i by omega, BitVec.ofInt_toInt]
  · rw [hfr i hi]
    show BitVec.ofInt 64 (((l.getD (fr + (i : Int) - fr).toNat 0 : Nat) : Int)) = _
    rw [show (fr + (i : Int) - fr).toNat = i by omega, BitVec.ofInt_natCast]

/-! ## 6. The lengths that s4/ used, and one call -/

namespace S4
open X86

def i8 (v : BitVec 64) : Bool := -128 ≤ v.toInt && v.toInt ≤ 127
def i32 (v : BitVec 64) : Bool := -2147483648 ≤ v.toInt && v.toInt ≤ 2147483647

/-- ModRM, SIB and displacement. -/
def eaLen (e : Ea) : Nat :=
  match e.base with
  | none => 6
  | some b => 1 + (if e.index.isSome || b = .rsp || b = .r12 then 1 else 0) +
      (if e.disp = 0 && b ≠ .rbp && b ≠ .r13 then 0 else if i8 e.disp then 1 else 4)

def hi (r : GPR) : Bool := [GPR.r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15].contains r

def ilen : X86.Op → Nat
  | .mov .q (.reg .rax false) (.imm _) => 10
  | .mov .q (.reg _ _) (.imm v) => if i32 v then 7 else 10
  | .mov .q (.reg _ _) (.reg _ _) => 3
  | .mov .q (.reg _ _) (.mem e) | .mov .q (.mem e) (.reg _ _) => 2 + eaLen e
  | .bin _ .q (.reg _ _) (.reg _ _) => 3
  | .bin _ .q (.reg r _) (.imm v) => if i8 v then 4 else if r = .rax then 6 else 7
  | .shift _ .q _ .cl => 3
  | .shift _ .q _ (.imm8 v) => if v = 1 then 3 else 4
  | .setcc _ _ => 3
  | .lea .q _ e => 2 + eaLen e
  | .push .q (.reg r _) | .pop .q (.reg r _) => if hi r then 2 else 1
  | .ret => 1
  | .jcc _ _ => 6
  | .jmp _ | .call _ => 5
  | _ => 1

theorem eaLen_le (e : Ea) : eaLen e ≤ 7 := by
  unfold eaLen
  split
  · omega
  · repeat' split
    all_goals omega

theorem ok_ite {c : Prop} [Decidable c] {a b : Nat} (ha : 1 ≤ a ∧ a ≤ 15) (hb : 1 ≤ b ∧ b ≤ 15) : 1 ≤ (if c then a else b) ∧ (if c then a else b) ≤ 15 := by
  by_cases h : c
  · rw [if_pos h]; exact ha
  · rw [if_neg h]; exact hb

theorem ok_ea (e : Ea) : 1 ≤ 2 + eaLen e ∧ 2 + eaLen e ≤ 15 := by
  have := eaLen_le e
  omega

theorem ok1 : 1 ≤ 1 ∧ 1 ≤ 15 := by decide
theorem ok2 : 1 ≤ 2 ∧ 2 ≤ 15 := by decide
theorem ok3 : 1 ≤ 3 ∧ 3 ≤ 15 := by decide
theorem ok4 : 1 ≤ 4 ∧ 4 ≤ 15 := by decide
theorem ok5 : 1 ≤ 5 ∧ 5 ≤ 15 := by decide
theorem ok6 : 1 ≤ 6 ∧ 6 ≤ 15 := by decide
theorem ok7 : 1 ≤ 7 ∧ 7 ≤ 15 := by decide
theorem ok10 : 1 ≤ 10 ∧ 10 ≤ 15 := by decide

/-- One row of the table, read by definition. -/
local macro "row" : tactic => `(tactic| first
  | exact ok_ea _
  | exact ok_ite ok7 ok10
  | exact ok_ite ok4 (ok_ite ok6 ok7)
  | exact ok_ite ok3 ok4
  | exact ok_ite ok2 ok1
  | exact ok1
  | exact ok3
  | exact ok5
  | exact ok6
  | exact ok10)

/-- **s4/EmitSudo.lean's table is one of those that `p1_ran` takes.** By the cases of the instruction, after which each row is read by definition: Lean's own split of this match runs out of recursion depth at any limit tried (bf-1418, attempts/IlenProbe1072.lean and IlenProbe1072b.lean). -/
theorem ilen_ok (o : X86.Op) : 1 ≤ ilen o ∧ ilen o ≤ 15 := by
  cases o with
  | mov sz d s =>
    cases sz <;> rcases d with ⟨r, h⟩ | e | v <;> rcases s with ⟨r', h'⟩ | e' | v' <;> first | row | (cases r <;> cases h <;> row)
  | bin k sz d s => cases sz <;> cases d <;> cases s <;> row
  | shift k sz d a => cases sz <;> cases a <;> row
  | lea sz d e => cases sz <;> row
  | push sz s => cases sz <;> cases s <;> row
  | pop sz d => cases sz <;> cases d <;> row
  | _ => row

end S4

/-- **On `\` NUL `a` NUL, k = 1, with a `size` of 2 or of anything else:** one argument, a lone backslash, and another behind it. The right text is `\` NUL. The code comes back and says that all is well, and `user_args` holds NUL `a` NUL. -/
theorem p1_ran_bug (size : Int) (hszR : inRange size = true) {ret0 : W} (hret : X86.canonical ret0 = true) {s : X86.Cpu} (h : Called [92, 0, 97, 0] 4 ret0 s) :
    ∃ n, (X86.runP (PR S4.ilen size 1) n s).rip = ret0 ∧ (X86.runP (PR S4.ilen size 1) n s).mem.readN 0x200130000000 8 = 0 ∧
      (X86.runP (PR S4.ilen size 1) n s).mem.readN 0x200300001000 8 = 0 ∧ (X86.runP (PR S4.ilen size 1) n s).mem.readN 0x200300001008 8 = 97 ∧
      (X86.runP (PR S4.ilen size 1) n s).mem.readN 0x200300001010 8 = 0 := by
  obtain ⟨n, -, h2, -, h4, -, -, hc, -, -⟩ := p1_ran S4.ilen_ok size 1 hszR (by decide) (by decide) [92, 0, 97, 0] (by decide) (by decide) 4 (by decide) [0, 97, 32] (by decide) (by decide) hret h
  exact ⟨n, h2, h4, hc 0 (by decide), hc 1 (by decide), hc 2 (by decide)⟩

/-- A machine that is so. The four cells of `user_args` and the one behind them hold 0x77, one of the two fillings of s4/sudo_p2_covered.py: an empty memory reads as 0, so without a filling a 0 in the buffer, or a cell "as it was", would not show whether it was written (row 1093). -/
def cpu0 : X86.Cpu :=
  { regs := { r14 := 0x200120000000, rbx := 0x200130000000, r12 := 0x2001000FFFE0, rsp := 0x2001100FFFF8 }, rip := 0x200000000000,
    mem := X86.Mem.empty.writeN 0x2001100FFFF8 0x500000 8 |>.writeN 0x200130000010 0x200100000000 8 |>.writeN 0x200130000018 0x200110000000 8
      |>.writeN 0x2001000FFFE0 0x200200001000 8 |>.writeN 0x2001000FFFE8 4 8 |>.writeN 0x2001000FFFF0 0x200300001000 8 |>.writeN 0x2001000FFFF8 4 8
      |>.writeN 0x200200001000 92 8 |>.writeN 0x200200001008 0 8 |>.writeN 0x200200001010 97 8 |>.writeN 0x200200001018 0 8
      |>.writeN 0x200300001000 0x77 8 |>.writeN 0x200300001008 0x77 8 |>.writeN 0x200300001010 0x77 8 |>.writeN 0x200300001018 0x77 8 |>.writeN 0x200300001020 0x77 8 }

theorem called0 : Called [92, 0, 97, 0] 4 0x500000 cpu0 where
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

/-- **No premise left,** at s4/'s lengths and addresses. -/
theorem p1_ran_closed : ∃ n, (X86.runP (PR S4.ilen 2 1) n cpu0).rip = 0x500000 ∧ (X86.runP (PR S4.ilen 2 1) n cpu0).mem.readN 0x200130000000 8 = 0 ∧
    (X86.runP (PR S4.ilen 2 1) n cpu0).mem.readN 0x200300001000 8 = 0 ∧ (X86.runP (PR S4.ilen 2 1) n cpu0).mem.readN 0x200300001008 8 = 97 ∧
    (X86.runP (PR S4.ilen 2 1) n cpu0).mem.readN 0x200300001010 8 = 0 :=
  p1_ran_bug 2 (by decide) (by decide) called0

end Brownfield.S2BRan

#print axioms Brownfield.S2BRan.size_bound
#print axioms Brownfield.S2BRan.layU_ok
#print axioms Brownfield.S2BRan.p1_ran
#print axioms Brownfield.S2BRan.S4.ilen_ok
#print axioms Brownfield.S2BRan.p1_ran_bug
#print axioms Brownfield.S2BRan.p1_ran_closed
