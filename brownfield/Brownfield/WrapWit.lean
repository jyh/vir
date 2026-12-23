/-
  Rows 1000 and 1001 (PREDICTIONS-WRAPPER addendum 1, WW1 to WW5): `crc32_wrapped` at ONE closed call, so that its 24 premises are known to be met together.
  crc 0, len 2, the bytes 'a' 'b' at buf = 0x300000; the work area at w = 0x200000 with zlib's table in it; rsp = 0x7FF000 holding the return address
  0x500000; one program: the compiled crc32_z (lower3u, ilen15, base0) and, after it in the code list, the wrapper's four parts placed at 0x100000.
  No memory cell is read back through the table's 256 writes by evaluation (`putN_read`, `readN_writeN`); the two bytes of buf are, by the kernel, in `wx_val`.
-/
import Brownfield.WrapCrc
import Brownfield.X86Concrete

namespace Brownfield.WR.Wit
open VIRC X86 S3 VIRL2 Brownfield.BH Brownfield.LoaderB Brownfield.WS Brownfield.WL Brownfield.WM

/-! ### the program -/

/-- The compiled crc32_z, its context and its code, at ilen15 and base0. -/
def wxC : Ctx3 := S3.ctxOfU ilen15 Brownfield.S2BX.cvFnT Brownfield.S2BX.cvFnP base0
def wxLow : Program := S3.lower3u ilen15 Brownfield.S2BX.cvFnT Brownfield.S2BX.cvFnP base0

/-- The wrapper's address; the loop's and its exit's from the sizes of what comes before them. -/
def wxA : W := 0x100000
def wxH : W := wxA + BitVec.ofNat 64 (bytes wxC (proL.map SL.ai))
def wxE : W := wxH + BitVec.ofNat 64 (bytes wxC (copyLoop wxH 0))

/-- The wrapper's four parts, one list. -/
def wxL : List AI :=
  proL.map SL.ai ++ (copyLoop wxH wxE ++ ((tailL.map SL.ai ++ [.callA base0]) ++ (epiL.map SL.ai ++ [.op .ret])))

/-- The one program: the compiled code, then the wrapper. -/
def wxP : Program := { code := wxLow.code ++ S3.asm wxC wxA wxL }

theorem wxC_ilen : ∀ o, 1 ≤ wxC.ilen o := fun _ => (by decide : 1 ≤ 15)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- The compiled program's size, as a bound only (true by a margin of about 2^22; no control touches it). -/
theorem wxBytes_lt : bytes wxC (allCode wxC Brownfield.S2BX.cvFnT Brownfield.S2BX.cvFnP) < 2 ^ 40 := by decide +kernel

theorem wxBytes64 : bytes wxC (allCode wxC Brownfield.S2BX.cvFnT Brownfield.S2BX.cvFnP) < 2 ^ 64 := Nat.lt_trans wxBytes_lt (by decide)

theorem wxL_le : bytes wxC wxL ≤ 4096 := by decide +kernel
theorem wxA_toNat : wxA.toNat = 0x100000 := by decide +kernel
theorem wxB_toNat : base0.toNat = 0x400000 := by decide +kernel

/-- Every address of a placed list is at or above its start, when the list does not wrap (`asm_at_le`'s other half). -/
theorem wx_asm_ge (C : Ctx3) (pc : W) (l : List AI) (hpc : pc.toNat + bytes C l < 2 ^ 64)
    {a : W} {i : X86.Instr} (hm : (a, i) ∈ S3.asm C pc l) : pc.toNat ≤ a.toNat := by
  obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp hm
  have hj' : j < l.length := by rwa [S3.asm_length] at hj
  rw [S3.asm_getElem C pc l j hj'] at he
  have ha : S3.addrAt C pc l j = a := congrArg Prod.fst he
  subst ha
  have hle := S3.bytes_take_le C l j
  simp only [S3.addrAt, BitVec.toNat_add, BitVec.toNat_ofNat]
  have := pc.isLt
  omega

/-! ### a code list in two parts: the first answers where it can, the second where the first has nothing -/

theorem map_or_some {α β : Type} {f : α → β} {x y : Option α} {b : β} (h : x.map f = some b) : (x.or y).map f = some b := by
  cases x with
  | none => simp at h
  | some q => exact h

theorem find?_app_none {α : Type} {l₁ l₂ : List α} {P : α → Bool} (h : ∀ x ∈ l₁, P x = false) : (l₁ ++ l₂).find? P = l₂.find? P := by
  rw [List.find?_append, List.find?_eq_none.2 (fun x hx => by simp [h x hx])]
  rfl

theorem at?_app_left {p : Program} {l : List (W × X86.Instr)} {a : W} {i : X86.Instr} (h : p.at? a = some i) :
    ({ code := p.code ++ l } : Program).at? a = some i := by
  simp only [Program.at?, List.find?_append] at h ⊢
  exact map_or_some h

theorem at?_app_right {p : Program} {l : List (W × X86.Instr)} {a : W} (h : ∀ q ∈ p.code, q.1 ≠ a) :
    ({ code := p.code ++ l } : Program).at? a = ({ code := l } : Program).at? a := by
  simp only [Program.at?]
  rw [find?_app_none]
  intro q hq
  simpa using h q hq

/-- No address of the compiled program lies below base0. -/
theorem wxLow_ne {a : W} (ha : a.toNat < base0.toNat) : ∀ q ∈ wxLow.code, q.1 ≠ a := by
  rintro ⟨x, i⟩ hq e
  have e' : x = a := e
  have hq' : (x, i) ∈ S3.asm wxC base0 (allCode wxC Brownfield.S2BX.cvFnT Brownfield.S2BX.cvFnP) := hq
  have hb := wxBytes_lt
  have hB := wxB_toNat
  have hge := wx_asm_ge wxC base0 (allCode wxC Brownfield.S2BX.cvFnT Brownfield.S2BX.cvFnP) (by omega) hq'
  subst e'
  omega

/-! ### the code facts -/

/-- The wrapper is what the program fetches at its addresses: they lie below base0. -/
theorem wxCode : CodeAt wxC wxP wxA wxL := by
  intro j hj
  have hlt : (S3.addrAt wxC wxA wxL j).toNat < base0.toNat := by
    have hle := S3.bytes_take_le wxC wxL j
    have hL := wxL_le
    have hA := wxA_toNat
    have hB := wxB_toNat
    simp only [S3.addrAt, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [wxP, at?_app_right (wxLow_ne hlt)]
  exact codeAt_asm wxC_ilen wxA wxL (by have := wxL_le; omega) j hj

theorem wxCP : CodeAt wxC wxP wxA (proL.map SL.ai) := codeAt_left wxCode

theorem wxR1 : CodeAt wxC wxP wxH (copyLoop wxH wxE ++ ((tailL.map SL.ai ++ [.callA base0]) ++ (epiL.map SL.ai ++ [.op .ret]))) :=
  codeAt_right (a := proL.map SL.ai) wxCode

theorem wxCL : CodeAt wxC wxP wxH (copyLoop wxH wxE) := codeAt_left wxR1

theorem wxR2 : CodeAt wxC wxP wxE ((tailL.map SL.ai ++ [.callA base0]) ++ (epiL.map SL.ai ++ [.op .ret])) := by
  have h := codeAt_right wxR1
  have e : wxH + BitVec.ofNat 64 (bytes wxC (copyLoop wxH wxE)) = wxE := by decide +kernel
  rw [e] at h
  exact h

theorem wxCT : CodeAt wxC wxP wxE (tailL.map SL.ai ++ [.callA base0]) := codeAt_left wxR2

theorem wxCX : CodeAt wxC wxP (wxE + BitVec.ofNat 64 (bytes wxC (tailL.map SL.ai)) + 5) (epiL.map SL.ai ++ [.op .ret]) := by
  have h := codeAt_right wxR2
  have e : wxE + BitVec.ofNat 64 (bytes wxC (tailL.map SL.ai ++ [.callA base0])) = wxE + BitVec.ofNat 64 (bytes wxC (tailL.map SL.ai)) + 5 := by
    decide +kernel
  rw [e] at h
  exact h

theorem wxCE : canonical wxE = true := by decide +kernel
theorem wxCH : canonical wxH = true := by decide +kernel
theorem wxCB : canonical base0 = true := by decide +kernel

theorem wxSub : ∀ a i, (S3.lower3u ilen15 Brownfield.S2BX.cvFnT Brownfield.S2BX.cvFnP base0).at? a = some i → wxP.at? a = some i :=
  fun _ _ h => at?_app_left (p := wxLow) h

/-- Every address the program defines is canonical: the compiled code's lie in [base0, base0 + 2^40], the wrapper's in [wxA, wxA + 4096]. -/
theorem wxCanon : ∀ a i, wxP.at? a = some i → canonical a = true := by
  intro a i h
  have hm : (a, i) ∈ wxLow.code ++ S3.asm wxC wxA wxL := X86.at?_mem_at h
  have hb := wxBytes_lt
  have hL := wxL_le
  have hA := wxA_toNat
  have hB := wxB_toNat
  apply canonical_of_lt
  rcases List.mem_append.1 hm with h1 | h2
  · have h1' : (a, i) ∈ S3.asm wxC base0 (allCode wxC Brownfield.S2BX.cvFnT Brownfield.S2BX.cvFnP) := h1
    have := asm_at_le wxC base0 (allCode wxC Brownfield.S2BX.cvFnT Brownfield.S2BX.cvFnP) (by omega) h1'
    omega
  · have := asm_at_le wxC wxA wxL (by omega) h2
    omega

/-! ### the caller's state -/

def wxW : W := 0x200000
def wxBuf : W := 0x300000
def wxRsp : W := 0x7FF000
def wxRet : W := 0x500000

/-- zlib's table entry j as a word. -/
def wxTbl (j : Nat) : W := BitVec.ofInt 64 (tl_crc32_cv_crc_table_init.getD j 0)

/-- The caller's memory: zlib's table at w, the bytes 'a' 'b' at buf, the return address at rsp. -/
def wxMem : Mem := ((putN wxTbl wxW Mem.empty 256).writeN wxBuf 0x6261 8).writeN wxRsp wxRet 8

/-- The caller's state at the call: rdi = crc, rsi = buf, rdx = len, rcx = w. -/
def wxS : Cpu :=
  { regs := { rdi := BitVec.ofInt 64 0, rsi := wxBuf, rdx := BitVec.ofNat 64 2, rcx := wxW, rsp := wxRsp }, rip := wxA, mem := wxMem }

theorem wxW_toNat : wxW.toNat = 0x200000 := by decide +kernel
theorem wxBuf_toNat : wxBuf.toNat = 0x300000 := by decide +kernel
theorem wxRsp_toNat : wxRsp.toNat = 0x7FF000 := by decide +kernel

theorem wxWork : WorkOk wxW 2 := by unfold WorkOk; decide +kernel
theorem wxBufA : BufApart wxBuf wxW 2 := by unfold BufApart; decide +kernel

/-- Two words at least 8 bytes apart do not meet. -/
theorem apartW {a a' : W} (h : a.toNat + 8 ≤ a'.toNat ∧ a'.toNat + 8 ≤ 2 ^ 64 ∨ a'.toNat + 8 ≤ a.toNat ∧ a.toNat + 8 ≤ 2 ^ 64) :
    VIRBridge.Apart a a' := by
  intro i j hi hj e
  have e' := congrArg BitVec.toNat e
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at e'
  omega

theorem cellW (k : Nat) (hk : k < 256) : (wxW + BitVec.ofNat 64 (8 * k)).toNat = 0x200000 + 8 * k := by
  rw [wtoNat (w := wxW) (c := 8 * k) (by rw [wxW_toNat]; omega), wxW_toNat]

theorem wxTbl_toInt : ∀ j, j < 256 → (wxTbl j).toInt = tl_crc32_cv_crc_table_init.getD j 0 := by decide +kernel

/-- The table premise: each of the 256 words at w, read through the two later writes by apartness and out of `putN` by induction. -/
theorem wxInit : ∀ j : Nat, j < 256 → (rd wxS.mem (wxW + BitVec.ofNat 64 (8 * j))).toInt = tl_crc32_cv_crc_table_init.getD j 0 := by
  intro j hj
  have hc := cellW j hj
  have hR := wxRsp_toNat
  have hBf := wxBuf_toNat
  have e : rd wxS.mem (wxW + BitVec.ofNat 64 (8 * j)) = wxTbl j := by
    show Mem.readN wxMem (wxW + BitVec.ofNat 64 (8 * j)) 8 = wxTbl j
    unfold wxMem
    rw [VIRBridge.readN_writeN_apart _ wxRsp (wxW + BitVec.ofNat 64 (8 * j)) _ (apartW (by rw [hR, hc]; omega)),
      VIRBridge.readN_writeN_apart _ wxBuf (wxW + BitVec.ofNat 64 (8 * j)) _ (apartW (by rw [hBf, hc]; omega))]
    exact putN_read wxTbl wxW Mem.empty 256 j hj (fun k l hk hl hkl => apartW (by rw [cellW k hk, cellW l hl]; omega))
  rw [e]
  exact wxTbl_toInt j hj

/-- The word at the caller's rsp is the return address. -/
theorem wxRet_eq : rd wxS.mem (wxS.regs.get .rsp + BitVec.ofNat 64 0) = wxRet := by
  have e : wxS.regs.get .rsp + BitVec.ofNat 64 0 = wxRsp := by decide +kernel
  rw [e]
  show Mem.readN wxMem wxRsp 8 = wxRet
  unfold wxMem
  exact VIRBridge.readN_writeN _ _ _

theorem wxRetC : canonical (rd wxS.mem (wxS.regs.get .rsp + BitVec.ofNat 64 0)) = true := by
  rw [wxRet_eq]; decide +kernel

/-! ### the witness -/

/-- **crc32_wrapped_at.** `crc32_wrapped` at the closed call: every premise met, none left. -/
def crc32_wrapped_at :=
  crc32_wrapped (ilen := ilen15) (base := base0) (A := wxA) (H := wxH) (E := wxE) (C := wxC) (p := wxP) (s0 := wxS) (w := wxW)
    (buf := wxBuf) (n := 2) (crcI := 0) rfl wxSub (fun _ => (by decide : 1 ≤ 15)) wxBytes64 wxCanon wxCP rfl wxCL wxCE wxCH wxCT wxCB
    wxCX rfl rfl rfl rfl rfl rfl (by decide) wxWork wxBufA wxInit wxRetC

/-- The value at the closed call, by the kernel: crc32_z of the two bytes at buf, 'a' and 'b', from crc 0 (zlib's crc32(0, "ab", 2)). -/
theorem wx_val : Brownfield.CRS.crc32Val 0 (fbW wxS.mem wxBuf wxW 2) (bB wxW) 2 = 0x9e83486d#64 := by decide +kernel

/-- **crc32_wrapped_ab.** At the closed call, the caller is back at its return address within 3503 + 302 · 2 steps, with 0x9e83486d in rax. -/
theorem crc32_wrapped_ab : ∃ N, N ≤ 3503 + 302 * 2 ∧ (runP wxP N wxS).stopped = false ∧ (runP wxP N wxS).rip = wxRet ∧
    (runP wxP N wxS).regs.get .rax = 0x9e83486d#64 := by
  obtain ⟨N, hN, hs, hr, -, hv, -⟩ := crc32_wrapped_at
  exact ⟨N, hN, hs, hr.trans wxRet_eq, hv.trans wx_val⟩

end Brownfield.WR.Wit

#print axioms Brownfield.WR.Wit.crc32_wrapped_at
#print axioms Brownfield.WR.Wit.wx_val
#print axioms Brownfield.WR.Wit.crc32_wrapped_ab
