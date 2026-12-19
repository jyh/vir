/-
  Rows 1000 and 1001 (DESIGN-WRAPPER-CODE.md, step 6; PREDICTIONS-WRAPPER WR3): `crc32_wrapped`, the compiled crc32_z as a function that a C program
  calls. From a state as a C caller leaves it (rdi = crc, rsi = buf, rdx = len, rcx = w, [rsp] its return address), a program that contains the wrapper
  (prologue, copy loop, call, epilogue) and the compiled crc32_z reaches the return address, with rsp 8 higher, rax the CRC-32 of the len bytes at buf, and
  rbx, rbp, r12 to r15 as they were, within 3503 + 302 len steps.
  The composition of wrap_run (WrapRun.lean), driver_of (WrapDriver.lean), crc32_x86_in (WrapIn.lean) and wrap_done (WrapDone.lean).
-/
import Brownfield.WrapDone
import Brownfield.WrapDriver
import Brownfield.WrapIn

namespace Brownfield.WR
open VIRC X86 S3 VIRL2 Brownfield.BH Brownfield.LoaderB Brownfield.WS Brownfield.WL Brownfield.WM

set_option maxRecDepth 200000 in
/-- The compiled crc32_z's main code needs at most 15 words of the operand buffer (`wlay`'s bufN). -/
theorem cvFnP_need : S3.needW Brownfield.S2BX.cvFnP ≤ 15 := by decide +kernel

set_option maxRecDepth 200000 in
/-- And so does each function of its table. -/
theorem cvFnT_need : ∀ x ∈ Brownfield.S2BX.cvFnT, S3.needW x.2 ≤ 15 := by decide +kernel

/-- Every cell of the wrapper's store holds an int in range: the bytes, the caller's words, the saved registers. -/
theorem wst_cells {m0 : Mem} {regs : Regs} {w buf : W} {n : Nat} : CellsInR (wst w n (fbW m0 buf w n) (fgW m0 w) (fsW regs w)) := by
  refine st3_cells (fun a _ => ?_) (fun a _ => inRange_toInt (w := .w64) _) (fun a _ => inRange_toInt (w := .w64) _)
  unfold fbW
  split_ifs
  · have hb : (m0.read (buf + BitVec.ofNat 64 (a - bB w).toNat)).toNat < 256 := (m0.read _).isLt
    unfold inRange
    simp only [decide_eq_true_eq]
    omega
  · decide

/-- **crc32_wrapped.** -/
theorem crc32_wrapped {ilen : X86.Op → Nat} {base A H E : W} {C : Ctx3} {p : Program} {s0 : Cpu} {w buf : W} {n : Nat} {crcI : Int}
    (hCdef : C = S3.ctxOfU ilen Brownfield.S2BX.cvFnT Brownfield.S2BX.cvFnP base)
    (hsub : ∀ a i, (S3.lower3u ilen Brownfield.S2BX.cvFnT Brownfield.S2BX.cvFnP base).at? a = some i → p.at? a = some i)
    (hC : ∀ o, 1 ≤ ilen o) (hbytes : S3.bytes C (S3.allCode C Brownfield.S2BX.cvFnT Brownfield.S2BX.cvFnP) < 2 ^ 64)
    (hcanon : ∀ a i, p.at? a = some i → canonical a = true)
    (hcP : CodeAt C p A (proL.map SL.ai)) (hH : H = A + BitVec.ofNat 64 (bytes C (proL.map SL.ai)))
    (hcL : CodeAt C p H (copyLoop H E)) (hcE : canonical E = true) (hcH : canonical H = true)
    (hcT : CodeAt C p E (tailL.map SL.ai ++ [.callA base])) (hcb : canonical base = true)
    (hcX : CodeAt C p (E + BitVec.ofNat 64 (bytes C (tailL.map SL.ai)) + 5) (epiL.map SL.ai ++ [.op .ret]))
    (hs : s0.stopped = false) (hrip : s0.rip = A) (hw : s0.regs.get .rcx = w) (hbuf : s0.regs.get .rsi = buf)
    (hcrc : s0.regs.get .rdi = BitVec.ofInt 64 crcI) (hlen : s0.regs.get .rdx = BitVec.ofNat 64 n) (hcrcR : inRange crcI = true)
    (h : WorkOk w n) (hb : BufApart buf w n)
    (hinit : ∀ j : Nat, j < 256 → (rd s0.mem (w + BitVec.ofNat 64 (8 * j))).toInt = tl_crc32_cv_crc_table_init.getD j 0)
    (hret : canonical (rd s0.mem (s0.regs.get .rsp + BitVec.ofNat 64 0)) = true) :
    ∃ N, N ≤ 3503 + 302 * n ∧ (runP p N s0).stopped = false ∧ (runP p N s0).rip = rd s0.mem (s0.regs.get .rsp + BitVec.ofNat 64 0) ∧
      (runP p N s0).regs.get .rsp = s0.regs.get .rsp + 8 ∧
      (runP p N s0).regs.get .rax = Brownfield.CRS.crc32Val crcI (fbW s0.mem buf w n) (bB w) n ∧
      (runP p N s0).regs.get .rbx = s0.regs.get .rbx ∧ (runP p N s0).regs.get .rbp = s0.regs.get .rbp ∧
      (runP p N s0).regs.get .r12 = s0.regs.get .r12 ∧ (runP p N s0).regs.get .r13 = s0.regs.get .r13 ∧
      (runP p N s0).regs.get .r14 = s0.regs.get .r14 ∧ (runP p N s0).regs.get .r15 = s0.regs.get .r15 := by
  have h' := h
  obtain ⟨h8, hf⟩ := h'
  -- 1. from the caller's state to base
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := wrap_run hcP hH hcL hcE hcH hcT hcb hs hrip hw hbuf hcrc hlen h hb
  generalize hsF : runP p (proL.length + (6 * n + 2) + tailL.length + 1) s0 = sF at a1 a2 a3 a4 a5 a6 a7
  -- 2. there, the compiled program's start state
  have hlenI : BitVec.ofInt 64 (n : Int) = BitVec.ofNat 64 n := BitVec.ofInt_natCast 64 n
  have eT : (BitVec.ofInt 64 (n : Int)).toNat = n := by rw [hlenI, BitVec.toNat_ofNat]; omega
  have hD := driver_of (X := E + BitVec.ofNat 64 (bytes C (tailL.map SL.ai)) + 5) (stubRet := base + BitVec.ofNat 64 (S3.bytes C (S3.stubHead C)))
    (crcI := crcI) (lenI := (n : Int)) h hb hlenI a1 a3 a4 a5 a6 a7
  have hinit' : ∀ j : Nat, j < 256 → fgW s0.mem w (gB w + j) = tl_crc32_cv_crc_table_init.getD j 0 := by
    intro j hj
    unfold fgW
    have ei : (gB w + (j : Int) - gB w).toNat = j := by omega
    rw [ei]
    exact hinit j hj
  have hg : (regSt (bB w) (n + 1) (fbW s0.mem buf w n) ⊎ regSt (gB w) 256 (fgW s0.mem w) ⊎ regSt (fB w) 8 (fsW (rS s0) w)).R.lookup (gB w) =
      some 256 := by
    have e := st3_R (p₁ := bB w) (n₁ := n + 1) (f₁ := fbW s0.mem buf w n) (p₂ := gB w) (n₂ := 256) (f₂ := fgW s0.mem w) (p₃ := fB w) (n₃ := 8)
      (f₃ := fsW (rS s0) w) (gB w)
    rw [if_neg (show gB w ≠ bB w by unfold gB bB; omega), if_pos rfl] at e
    exact e
  have hbl : (regSt (bB w) (n + 1) (fbW s0.mem buf w n) ⊎ regSt (gB w) 256 (fgW s0.mem w) ⊎ regSt (fB w) 8 (fsW (rS s0) w)).R.lookup (bB w) =
      some (n + 1) := by
    have e := st3_R (p₁ := bB w) (n₁ := n + 1) (f₁ := fbW s0.mem buf w n) (p₂ := gB w) (n₂ := 256) (f₂ := fgW s0.mem w) (p₃ := fB w) (n₃ := 8)
      (f₃ := fsW (rS s0) w) (bB w)
    rw [if_pos rfl] at e
    exact e
  have hretc : canonical (E + BitVec.ofNat 64 (bytes C (tailL.map SL.ai)) + 5) = true := hcanon _ _ (codeAt_head hcX)
  have hEnv : 8 * 258 ≤ (w + BitVec.ofNat 64 4328).toNat - (w + BitVec.ofNat 64 2264).toNat := by
    rw [wtoNat (by omega), wtoNat (by omega)]; omega
  have hStk : 16 * (1 + 2) + 8 ≤ (w + BitVec.ofNat 64 4496).toNat + 8 - (w + BitVec.ofNat 64 4376).toNat := by
    rw [wtoNat (by omega), wtoNat (by omega)]; omega
  -- 3. the compiled run, with its final memory and frame
  obtain ⟨σ', mm, hmm, ⟨ws, m', hR, hv, -, hm', -⟩, σq, hdq, hσ', -⟩ :=
    Brownfield.S2BX.crc32_x86_in (L := wlay w n (E + BitVec.ofNat 64 (bytes C (tailL.map SL.ai)) + 5) (base + BitVec.ofNat 64 (S3.bytes C (S3.stubHead C)))
        (fbW s0.mem buf w n) (fgW s0.mem w) (fsW (rS s0) w))
      crcI (n : Int) (gB w) (bB w) (n + 1) (fbW s0.mem buf w n) (fgW s0.mem w) hcrcR
      (by unfold inRange; simp only [decide_eq_true_eq]; omega) (by rw [eT]; omega) hinit'
      (regSt (bB w) (n + 1) (fbW s0.mem buf w n) ⊎ regSt (gB w) 256 (fgW s0.mem w)) (regSt (fB w) 8 (fsW (rS s0) w))
      (st3_sep (f₃ := fsW (rS s0) w) (apart3 h)).1 (st3_sep (f₃ := fsW (rS s0) w) (apart3 h)).2 (wst_wf h) (wst_placed h) wst_cells hg hbl
      hCdef hsub hC hbytes cvFnP_need cvFnT_need (wlay_ok h wst_cells) hcanon hretc rfl hD a2 (fun _ ha => ha) hEnv hStk
  rw [hσ'] at hm'
  -- 4. the epilogue
  have hcan9 : canonical ((rS s0).get .r9) = true := by unfold rS; rw [Regs.get_set_same]; exact hret
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ := wrap_done h hR hm' hdq hv hcX hcan9
  have lP : proL.length = 28 := rfl
  have lT : tailL.length = 3 := rfl
  have lE : epiL.length = 10 := rfl
  have eN : runP p (proL.length + (6 * n + 2) + tailL.length + 1 + mm + (epiL.length + 1)) s0 = runP p (epiL.length + 1) (runP p mm sF) := by
    rw [runP_add p (proL.length + (6 * n + 2) + tailL.length + 1 + mm) (epiL.length + 1) s0,
      runP_add p (proL.length + (6 * n + 2) + tailL.length + 1) mm s0, hsF]
  refine ⟨proL.length + (6 * n + 2) + tailL.length + 1 + mm + (epiL.length + 1), ?_, ?_⟩
  · rw [eT] at hmm; rw [lP, lT, lE]; omega
  rw [eN]
  rw [eT] at e4
  have g : ∀ r : GPR, r ≠ .r9 → (rS s0).get r = s0.regs.get r := fun r hr => rS_ne hr
  refine ⟨e1, ?_, ?_, e4, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e2]; unfold rS; exact Regs.get_set_same _ _ _
  · rw [e3, g .rsp (by decide)]
  · rw [e5, g .rbx (by decide)]
  · rw [e6, g .rbp (by decide)]
  · rw [e7, g .r12 (by decide)]
  · rw [e8, g .r13 (by decide)]
  · rw [e9, g .r14 (by decide)]
  · rw [e10, g .r15 (by decide)]

end Brownfield.WR

#print axioms Brownfield.WR.cvFnP_need
#print axioms Brownfield.WR.cvFnT_need
#print axioms Brownfield.WR.wst_cells
#print axioms Brownfield.WR.crc32_wrapped
