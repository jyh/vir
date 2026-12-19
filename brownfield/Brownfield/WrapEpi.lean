/-
  Rows 1000 and 1001 (DESIGN-WRAPPER-CODE.md, step 5): the wrapper's epilogue at X, after the compiled program has returned. GENERIC in the work pointer.
  rax := [r14] (the CRC, the word the program left at buf); r8 := the saved return address; rbp, r12, r13, r14, r15 and rsp from the save area; rbx last;
  [rsp] := r8, so that `ret` reads the cell just written, whatever the run did to the caller's stack (no theorem says what a run writes outside its store).
-/
import Brownfield.WrapRun

namespace Brownfield.WR
open VIRC X86 S3 Brownfield.BH

/-- The epilogue's loads. Save slot k is at cb + 32 + 8 k, in savReg's order: rbx, rbp, r12, r13, r14, r15, rsp, the return address. -/
def epiLd : List SL :=
  [.ld .rax .r14 (BitVec.ofNat 64 0), .ld .r8 .rbx (BitVec.ofNat 64 88),
   .ld .rbp .rbx (BitVec.ofNat 64 40), .ld .r12 .rbx (BitVec.ofNat 64 48), .ld .r13 .rbx (BitVec.ofNat 64 56),
   .ld .r14 .rbx (BitVec.ofNat 64 64), .ld .r15 .rbx (BitVec.ofNat 64 72), .ld .rsp .rbx (BitVec.ofNat 64 80),
   .ld .rbx .rbx (BitVec.ofNat 64 32)]

/-- The epilogue before its `ret`: the loads, then [rsp] := r8. -/
def epiL : List SL := epiLd ++ [.st .rsp (BitVec.ofNat 64 0) .r8]

theorem epiLd_mem (C : Ctx3) (s : Cpu) : (execL C epiLd s).mem = s.mem := by
  simp only [epiLd, execL, SL.eff]

set_option maxRecDepth 200000 in
theorem epiLd_regs (C : Ctx3) (s : Cpu) :
    (execL C epiLd s).regs.get .rax = rd s.mem (s.regs.get .r14 + BitVec.ofNat 64 0) ∧
      (execL C epiLd s).regs.get .r8 = rd s.mem (s.regs.get .rbx + BitVec.ofNat 64 88) ∧
      (execL C epiLd s).regs.get .rbp = rd s.mem (s.regs.get .rbx + BitVec.ofNat 64 40) ∧
      (execL C epiLd s).regs.get .r12 = rd s.mem (s.regs.get .rbx + BitVec.ofNat 64 48) ∧
      (execL C epiLd s).regs.get .r13 = rd s.mem (s.regs.get .rbx + BitVec.ofNat 64 56) ∧
      (execL C epiLd s).regs.get .r14 = rd s.mem (s.regs.get .rbx + BitVec.ofNat 64 64) ∧
      (execL C epiLd s).regs.get .r15 = rd s.mem (s.regs.get .rbx + BitVec.ofNat 64 72) ∧
      (execL C epiLd s).regs.get .rsp = rd s.mem (s.regs.get .rbx + BitVec.ofNat 64 80) ∧
      (execL C epiLd s).regs.get .rbx = rd s.mem (s.regs.get .rbx + BitVec.ofNat 64 32) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [epiLd, execL, SL.eff, Regs.get_set_same, Regs.get_set_ne, ne_eq, reduceCtorEq, not_false_eq_true] <;> rfl

set_option maxRecDepth 200000 in
/-- The memory after the whole of `epiL`: [rsp] := r8, with the loads' values. -/
theorem epiL_mem (C : Ctx3) (s : Cpu) :
    (execL C epiL s).mem = s.mem.writeSize .q (rd s.mem (s.regs.get .rbx + BitVec.ofNat 64 80) + BitVec.ofNat 64 0)
      (rd s.mem (s.regs.get .rbx + BitVec.ofNat 64 88)) := by
  simp only [epiL, epiLd, List.cons_append, List.nil_append, execL, SL.eff, Regs.get_set_same, Regs.get_set_ne, ne_eq, reduceCtorEq,
    not_false_eq_true]

set_option maxRecDepth 200000 in
/-- The registers after the whole of `epiL`: the store changes none. -/
theorem epiL_regs (C : Ctx3) (s : Cpu) : (execL C epiL s).regs = (execL C epiLd s).regs := by
  simp only [epiL, epiLd, List.cons_append, List.nil_append, execL, SL.eff]

/-- One step more: `ret`. -/
theorem epi_ret {C : Ctx3} {p : Program} {X : W} {s : Cpu}
    (hc : CodeAt C p X (epiL.map SL.ai ++ [.op .ret])) (st : s.stopped = false) (hr : s.rip = X) :
    runP p (epiL.length + 1) s = stepP p (execL C epiL s) ∧ (execL C epiL s).stopped = false ∧ CodeAt C p (execL C epiL s).rip [.op .ret] := by
  obtain ⟨r3, st3, rip3⟩ := run_execL epiL s st (by rw [hr]; exact codeAt_left hc)
  have c4 : CodeAt C p (execL C epiL s).rip [.op .ret] := by rw [rip3, hr]; exact codeAt_right hc
  have split : runP p (epiL.length + 1) s = stepP p (execL C epiL s) := by rw [runP_add, r3]; rfl
  exact ⟨split, st3, c4⟩

/-- The eight saved words, read at cb + 32 + 8 k. -/
theorem sv_at {m : Mem} {cb : W} {sv : Nat → W} (hsv : ∀ k, k < 8 → rd m (cb + BitVec.ofNat 64 (32 + 8 * k)) = sv k) :
    rd m (cb + BitVec.ofNat 64 32) = sv 0 ∧ rd m (cb + BitVec.ofNat 64 40) = sv 1 ∧ rd m (cb + BitVec.ofNat 64 48) = sv 2 ∧
      rd m (cb + BitVec.ofNat 64 56) = sv 3 ∧ rd m (cb + BitVec.ofNat 64 64) = sv 4 ∧ rd m (cb + BitVec.ofNat 64 72) = sv 5 ∧
      rd m (cb + BitVec.ofNat 64 80) = sv 6 ∧ rd m (cb + BitVec.ofNat 64 88) = sv 7 :=
  ⟨hsv 0 (by decide), hsv 1 (by decide), hsv 2 (by decide), hsv 3 (by decide), hsv 4 (by decide), hsv 5 (by decide), hsv 6 (by decide),
    hsv 7 (by decide)⟩

theorem addZ (x : W) : x + BitVec.ofNat 64 0 = x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  simp only [Nat.zero_mod, Nat.add_zero]
  exact Nat.mod_eq_of_lt x.isLt

/-- The return slot after the epilogue: rsp is the saved rsp, and the cell there holds the saved return address, just written. -/
theorem epi_slot {C : Ctx3} {s : Cpu} {cb : W} {sv : Nat → W} (hbx : s.regs.get .rbx = cb)
    (v6 : rd s.mem (cb + BitVec.ofNat 64 80) = sv 6) (v7 : rd s.mem (cb + BitVec.ofNat 64 88) = sv 7) :
    (execL C epiL s).regs.get .rsp = sv 6 ∧ rd (execL C epiL s).mem ((execL C epiL s).regs.get .rsp) = sv 7 := by
  have xsp := (epiLd_regs C s).2.2.2.2.2.2.2.1
  have rsp : (execL C epiL s).regs.get .rsp = sv 6 := by rw [epiL_regs, xsp, hbx, v6]
  refine ⟨rsp, ?_⟩
  rw [rsp, epiL_mem, hbx, v6, v7, addZ, rd_write_same]

/-- The state after `ret`, read field by field, over any Cpu. -/
theorem ret_stopped (e : Cpu) (v a : W) : ({ e with regs := e.regs.set .rsp v, rip := a } : Cpu).stopped = e.stopped := rfl
theorem ret_rip (e : Cpu) (v a : W) : ({ e with regs := e.regs.set .rsp v, rip := a } : Cpu).rip = a := rfl
theorem ret_rsp (e : Cpu) (v a : W) : ({ e with regs := e.regs.set .rsp v, rip := a } : Cpu).regs.get .rsp = v := by
  show (e.regs.set .rsp v).get .rsp = v
  exact Regs.get_set_same _ _ _
theorem ret_get (e : Cpu) (v a : W) {r : GPR} (h : GPR.rsp ≠ r) : ({ e with regs := e.regs.set .rsp v, rip := a } : Cpu).regs.get r = e.regs.get r :=
  Regs.get_set_ne _ _ _ _ h

/-- **epi_run.** From a running state at X whose rbx is cb and whose save area at cb + 32 holds `sv`: after the epilogue and its `ret`, the machine runs at the
saved return address with rsp 8 above the saved rsp, rax the word at r14, and rbx, rbp, r12 to r15 the saved ones. -/
theorem epi_run {C : Ctx3} {p : Program} {X cb : W} {s : Cpu} {sv : Nat → W}
    (hc : CodeAt C p X (epiL.map SL.ai ++ [.op .ret])) (st : s.stopped = false) (hr : s.rip = X) (hbx : s.regs.get .rbx = cb)
    (hsv : ∀ k, k < 8 → rd s.mem (cb + BitVec.ofNat 64 (32 + 8 * k)) = sv k) (hcan : canonical (sv 7) = true) :
    (runP p (epiL.length + 1) s).stopped = false ∧ (runP p (epiL.length + 1) s).rip = sv 7 ∧
      (runP p (epiL.length + 1) s).regs.get .rsp = sv 6 + 8 ∧
      (runP p (epiL.length + 1) s).regs.get .rax = rd s.mem (s.regs.get .r14 + BitVec.ofNat 64 0) ∧
      (runP p (epiL.length + 1) s).regs.get .rbx = sv 0 ∧ (runP p (epiL.length + 1) s).regs.get .rbp = sv 1 ∧
      (runP p (epiL.length + 1) s).regs.get .r12 = sv 2 ∧ (runP p (epiL.length + 1) s).regs.get .r13 = sv 3 ∧
      (runP p (epiL.length + 1) s).regs.get .r14 = sv 4 ∧ (runP p (epiL.length + 1) s).regs.get .r15 = sv 5 := by
  obtain ⟨xax, -, xbp, x12, x13, x14, x15, xsp, xbx⟩ := epiLd_regs C s
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7⟩ := sv_at hsv
  obtain ⟨rsp, hret⟩ := epi_slot (C := C) hbx v6 v7
  obtain ⟨e, st3, c4⟩ := epi_ret hc st hr
  rw [e, stepP_ret st3 c4 (by rw [hret]; exact hcan)]
  have gax : (execL C epiL s).regs.get .rax = rd s.mem (s.regs.get .r14 + BitVec.ofNat 64 0) := by rw [epiL_regs, xax]
  have gbx : (execL C epiL s).regs.get .rbx = sv 0 := by rw [epiL_regs, xbx, hbx, v0]
  have gbp : (execL C epiL s).regs.get .rbp = sv 1 := by rw [epiL_regs, xbp, hbx, v1]
  have g12 : (execL C epiL s).regs.get .r12 = sv 2 := by rw [epiL_regs, x12, hbx, v2]
  have g13 : (execL C epiL s).regs.get .r13 = sv 3 := by rw [epiL_regs, x13, hbx, v3]
  have g14 : (execL C epiL s).regs.get .r14 = sv 4 := by rw [epiL_regs, x14, hbx, v4]
  have g15 : (execL C epiL s).regs.get .r15 = sv 5 := by rw [epiL_regs, x15, hbx, v5]
  rw [ret_stopped, ret_rip, ret_rsp, ret_get _ _ _ (show GPR.rsp ≠ GPR.rax by decide), ret_get _ _ _ (show GPR.rsp ≠ GPR.rbx by decide),
    ret_get _ _ _ (show GPR.rsp ≠ GPR.rbp by decide), ret_get _ _ _ (show GPR.rsp ≠ GPR.r12 by decide), ret_get _ _ _ (show GPR.rsp ≠ GPR.r13 by decide),
    ret_get _ _ _ (show GPR.rsp ≠ GPR.r14 by decide), ret_get _ _ _ (show GPR.rsp ≠ GPR.r15 by decide)]
  exact ⟨st3, hret, by rw [rsp], gax, gbx, gbp, g12, g13, g14, g15⟩

end Brownfield.WR

#print axioms Brownfield.WR.epiLd_regs
#print axioms Brownfield.WR.epiL_mem
#print axioms Brownfield.WR.epi_ret
#print axioms Brownfield.WR.epi_run
