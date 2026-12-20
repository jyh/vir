/-
  Rows 1000 and 1001 (DESIGN-WRAPPER-CODE.md, step 2 to the call): from the C caller's state to the compiled program's entry.
  - `tailL`: after the loop, the zero cell and rsp := rsp0 + 8; then `call base`;
  - `wrap_run`: the prologue, the loop, the tail and the call, run from the caller's state, end at base, running, with the memory `memF`
    (WrapRep.lean) and r14, rbx, r12, rsp at the work area's buf, cb, env0 and rsp0.
-/
import Brownfield.WrapRep

namespace Brownfield.WR
open VIRC X86 S3 VIRL2 Brownfield.BH Brownfield.LoaderB Brownfield.WS Brownfield.WL Brownfield.WM

theorem putN_zero (f : Nat → W) (a : W) (m : Mem) : putN f a m 0 = m := rfl

def tailL : List SL := [.movi .r8 (BitVec.ofNat 64 0), .stIdx, .lea .rsp .rcx (BitVec.ofNat 64 4504)]

set_option maxRecDepth 200000 in
/-- The tail and the call, from any state at E with the copy's registers. -/
theorem tail_call {C : Ctx3} {p : Program} {E base : W} {s2 : Cpu} {w : W} {n : Nat} {MC : Mem}
    (hcT : CodeAt C p E (tailL.map SL.ai ++ [.callA base])) (hcb : canonical base = true) (hw : w.toNat + 4504 < 2 ^ 64)
    (st : s2.stopped = false) (hr : s2.rip = E) (hm : s2.mem = MC) (h9 : s2.regs.get .r9 = w + BitVec.ofNat 64 4504)
    (hax : s2.regs.get .rax = BitVec.ofNat 64 n) (hcx : s2.regs.get .rcx = w) :
    (runP p (tailL.length + 1) s2).stopped = false ∧ (runP p (tailL.length + 1) s2).rip = base ∧
      (runP p (tailL.length + 1) s2).mem = (MC.writeSize .q (w + BitVec.ofNat 64 4504 + BitVec.ofNat 64 n * 8) (BitVec.ofNat 64 0)).writeSize .q
        (w + BitVec.ofNat 64 4496) (E + BitVec.ofNat 64 (bytes C (tailL.map SL.ai)) + 5) ∧
      (runP p (tailL.length + 1) s2).regs.get .rsp = w + BitVec.ofNat 64 4496 ∧
      ∀ r, r ≠ .r8 → r ≠ .rsp → (runP p (tailL.length + 1) s2).regs.get r = s2.regs.get r := by
  obtain ⟨r3, st3, rip3⟩ := run_execL tailL s2 st (by rw [hr]; exact codeAt_left hcT)
  have c4 : CodeAt C p (execL C tailL s2).rip [.callA base] := by rw [rip3, hr]; exact codeAt_right hcT
  have e4 := stepP_callA st3 c4 hcb
  have m3 : (execL C tailL s2).mem = MC.writeSize .q (w + BitVec.ofNat 64 4504 + BitVec.ofNat 64 n * 8) (BitVec.ofNat 64 0) := by
    simp only [tailL, execL, SL.eff, Regs.get_set_same, Regs.get_set_ne, ne_eq, reduceCtorEq, not_false_eq_true]
    rw [hm, h9, hax]
  have rsp3 : (execL C tailL s2).regs.get .rsp = w + BitVec.ofNat 64 4504 := by
    simp only [tailL, execL, SL.eff, Regs.get_set_same, Regs.get_set_ne, ne_eq, reduceCtorEq, not_false_eq_true]
    rw [hcx]
  have r3' : ∀ r, r ≠ .r8 → r ≠ .rsp → (execL C tailL s2).regs.get r = s2.regs.get r := by
    intro r a b; simp only [tailL, execL, SL.eff]
    rw [Regs.get_set_ne _ _ _ _ (Ne.symm b), Regs.get_set_ne _ _ _ _ (Ne.symm a)]
  have e8 : w + BitVec.ofNat 64 4504 - 8 = w + BitVec.ofNat 64 4496 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, wtoNat (by omega), wtoNat (by omega)]; simp; omega
  have split : runP p (tailL.length + 1) s2 = stepP p (execL C tailL s2) := by rw [runP_add, r3]; rfl
  rw [split, e4]
  refine ⟨by dsimp only [Cpu.stopped]; exact st3, rfl, ?_, ?_, fun r a b => ?_⟩
  · show (execL C tailL s2).mem.writeSize .q ((execL C tailL s2).regs.get .rsp - 8) ((execL C tailL s2).rip + 5) = _
    rw [m3, rsp3, e8, rip3, hr]
  · show ((execL C tailL s2).regs.set .rsp _).get .rsp = _
    rw [Regs.get_set_same, rsp3, e8]
  · show ((execL C tailL s2).regs.set .rsp _).get r = _
    rw [Regs.get_set_ne _ _ _ _ (Ne.symm b), r3' r a b]

set_option maxRecDepth 200000 in
/-- **wrap_run.** -/
theorem wrap_run {C : Ctx3} {p : Program} {A H E base : W} {s0 : Cpu} {w buf crc : W} {n : Nat}
    (hcP : CodeAt C p A (proL.map SL.ai)) (hH : H = A + BitVec.ofNat 64 (bytes C (proL.map SL.ai)))
    (hcL : CodeAt C p H (copyLoop H E)) (hcE : canonical E = true) (hcH : canonical H = true)
    (hcT : CodeAt C p E (tailL.map SL.ai ++ [.callA base])) (hcb : canonical base = true)
    (hs : s0.stopped = false) (hrip : s0.rip = A) (hw : s0.regs.get .rcx = w) (hbuf : s0.regs.get .rsi = buf)
    (hcrc : s0.regs.get .rdi = crc) (hlen : s0.regs.get .rdx = BitVec.ofNat 64 n) (h : WorkOk w n) (hb : BufApart buf w n) :
    (runP p (proL.length + (6 * n + 2) + tailL.length + 1) s0).stopped = false ∧
      (runP p (proL.length + (6 * n + 2) + tailL.length + 1) s0).rip = base ∧
      (runP p (proL.length + (6 * n + 2) + tailL.length + 1) s0).mem =
        memF s0.mem (rS s0) w buf crc (BitVec.ofNat 64 n) (E + BitVec.ofNat 64 (bytes C (tailL.map SL.ai)) + 5) n ∧
      (runP p (proL.length + (6 * n + 2) + tailL.length + 1) s0).regs.get .r14 = w + BitVec.ofNat 64 2144 ∧
      (runP p (proL.length + (6 * n + 2) + tailL.length + 1) s0).regs.get .rbx = w + BitVec.ofNat 64 2048 ∧
      (runP p (proL.length + (6 * n + 2) + tailL.length + 1) s0).regs.get .r12 = w + BitVec.ofNat 64 4328 ∧
      (runP p (proL.length + (6 * n + 2) + tailL.length + 1) s0).regs.get .rsp = w + BitVec.ofNat 64 4496 := by
  have h' := h
  obtain ⟨h8, hf⟩ := h'
  obtain ⟨hb1, hb2⟩ := hb
  -- 1. the prologue
  obtain ⟨r1, st1, rip1⟩ := run_execL proL s0 hs (by rw [hrip]; exact hcP)
  have ea := execL_append C proSave proSet s0
  obtain ⟨ms, rs⟩ := pro_save C s0
  obtain ⟨m1, x14, x12, x12', x9, xax, xcx, xsi, xdx⟩ := pro_set C (execL C proSave s0)
  have g : ∀ r, r ≠ .r8 → r ≠ .r9 → (execL C proSave s0).regs.get r = s0.regs.get r := fun r hr hr9 => by
    rw [rs, Regs.get_set_ne _ _ _ _ (Ne.symm hr)]; exact rS_ne hr9
  generalize hs1 : execL C proL s0 = s1 at r1 st1 rip1
  have e1 : s1 = execL C proSet (execL C proSave s0) := hs1 ▸ ea
  have mem1 : s1.mem = mem3 s0.mem (rS s0) w crc (BitVec.ofNat 64 n) := by
    rw [e1, m1, ms, g .rcx (by decide) (by decide), g .rdi (by decide) (by decide), g .rdx (by decide) (by decide), hw, hcrc, hlen]; rfl
  have q : ∀ (P : Cpu → Prop), P (execL C proSet (execL C proSave s0)) → P s1 := fun P hp => by rw [e1]; exact hp
  have s1rcx : s1.regs.get .rcx = w := q (fun s => s.regs.get .rcx = w) (by rw [xcx, g .rcx (by decide) (by decide), hw])
  have s1rsi : s1.regs.get .rsi = buf := q (fun s => s.regs.get .rsi = buf) (by rw [xsi, g .rsi (by decide) (by decide), hbuf])
  have s1rdx : s1.regs.get .rdx = BitVec.ofNat 64 n := q (fun s => s.regs.get .rdx = _) (by rw [xdx, g .rdx (by decide) (by decide), hlen])
  have s1rax : s1.regs.get .rax = BitVec.ofNat 64 0 := q (fun s => s.regs.get .rax = _) xax
  have s1r9 : s1.regs.get .r9 = w + BitVec.ofNat 64 4504 := q (fun s => s.regs.get .r9 = _) (by rw [x9, g .rcx (by decide) (by decide), hw])
  have s1r14 : s1.regs.get .r14 = w + BitVec.ofNat 64 2144 := q (fun s => s.regs.get .r14 = _) (by rw [x12, g .rcx (by decide) (by decide), hw])
  have s1rbx : s1.regs.get .rbx = w + BitVec.ofNat 64 2048 := q (fun s => s.regs.get .rbx = _) (by rw [x14, g .rcx (by decide) (by decide), hw])
  have s1r12 : s1.regs.get .r12 = w + BitVec.ofNat 64 4328 := q (fun s => s.regs.get .r12 = _) (by rw [x12', g .rcx (by decide) (by decide), hw])
  -- 2. the loop
  have hap : ∀ k, k < n → ∀ k', k' < n → ∀ i, i < 8 →
      w + BitVec.ofNat 64 4504 + BitVec.ofNat 64 (8 * k') + BitVec.ofNat 64 i ≠ buf + BitVec.ofNat 64 k := by
    intro k hk k' hk' i hi e
    have := congrArg BitVec.toNat e
    have t1 : (w + BitVec.ofNat 64 4504).toNat = w.toNat + 4504 := wtoNat (by omega)
    have t2 : (w + BitVec.ofNat 64 4504 + BitVec.ofNat 64 (8 * k')).toNat = w.toNat + 4504 + 8 * k' := by rw [wtoNat (by rw [t1]; omega), t1]
    have t3 : (w + BitVec.ofNat 64 4504 + BitVec.ofNat 64 (8 * k') + BitVec.ofNat 64 i).toNat = w.toNat + 4504 + 8 * k' + i := by
      rw [wtoNat (by rw [t2]; omega), t2]
    have t4 : (buf + BitVec.ofNat 64 k).toNat = buf.toNat + k := add_toNat (by omega)
    rw [t3, t4] at this
    omega
  obtain ⟨f1, f2, f3, f4, f5⟩ := copy_loop (m0 := mem3 s0.mem (rS s0) w crc (BitVec.ofNat 64 n)) (src := buf) hcL hcE hcH (by omega) hap n 0 s1
    (by omega) st1 (by rw [rip1, hrip]; exact hH.symm) s1rax s1rdx s1rsi s1r9 (mem1.trans (putN_zero _ _ _).symm)
  generalize hs2 : runP p (6 * n + 2) s1 = s2 at f1 f2 f3 f4 f5
  -- 3. the tail and the call
  obtain ⟨g1, g2, g3, g4, g5⟩ := tail_call (w := w) (n := n) (MC := putN (cellOf (mem3 s0.mem (rS s0) w crc (BitVec.ofNat 64 n)) buf) (w + BitVec.ofNat 64 4504)
      (mem3 s0.mem (rS s0) w crc (BitVec.ofNat 64 n)) n) hcT hcb (by omega) f1 f2 f3 (by rw [f5 .r9 (by decide) (by decide), s1r9]) f4
    (by rw [f5 .rcx (by decide) (by decide), s1rcx])
  have split : runP p (proL.length + (6 * n + 2) + tailL.length + 1) s0 = runP p (tailL.length + 1) s2 := by
    rw [show proL.length + (6 * n + 2) + tailL.length + 1 = proL.length + (6 * n + 2) + (tailL.length + 1) by omega, runP_add p (proL.length + (6 * n + 2)) (tailL.length + 1) s0, runP_add p proL.length (6 * n + 2) s0, r1, hs2]
  rw [split]
  refine ⟨g1, g2, ?_, ?_, ?_, ?_, g4⟩
  · rw [g3]; rfl
  · rw [g5 .r14 (by decide) (by decide), f5 .r14 (by decide) (by decide), s1r14]
  · rw [g5 .rbx (by decide) (by decide), f5 .rbx (by decide) (by decide), s1rbx]
  · rw [g5 .r12 (by decide) (by decide), f5 .r12 (by decide) (by decide), s1r12]

end Brownfield.WR

#print axioms Brownfield.WR.tail_call
#print axioms Brownfield.WR.wrap_run
