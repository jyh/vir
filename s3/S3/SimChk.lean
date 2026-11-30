/-
  O95, the fixed-width layer at S3: §3's faulting operators (compiler/DECLARATIONS-S3.md, Addendum 23 on). The shifts' amount check
  `shGuard` is run once for the three shifts; the CL count is reduced to x86lean's imm8 step (`step_shift_cl`); each `chk` operator
  meets the class contract `OpSim` from SimMop, with `canonical C.fault` as its hypothesis. `opSim_of_s3ok` lives here, and Step3
  imports this module. x86lean's step equations are cited, never re-proved.
-/
import S3.SimMop

namespace S3
open VIRC X86

/-! ## `shGuard` restates the check; the emitted lists are those at 766f987 (Addendum 23) -/

theorem chkCode_shifts (C : Ctx3) (w : VIRL2.Width) :
    chkCode C w .shl = ldDC ++ [.op (.bin .cmp .q (.reg .rcx) (.imm (BitVec.ofNat 64 w.n))), .jccA .ae C.fault,
      .op (.shift .shl .q (.reg .rdx) .cl)] ++ zx w ∧
    chkCode C w .lshr = ldDC ++ [.op (.bin .cmp .q (.reg .rcx) (.imm (BitVec.ofNat 64 w.n))), .jccA .ae C.fault,
      .op (.shift .shr .q (.reg .rdx) .cl)] ++ zx w ∧
    chkCode C w .ashr = ldDC ++ [.op (.bin .cmp .q (.reg .rcx) (.imm (BitVec.ofNat 64 w.n))), .jccA .ae C.fault] ++
      sx w .rdx ++ [.op (.shift .sar .q (.reg .rdx) .cl)] ++ zx w := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [chkCode, shGuard]

/-! ## x86lean's shift by CL, by one reduction to its imm8 step -/

/-- **step_shift_cl.** x86lean's `step` reads the CL count as the low byte of rcx and is otherwise the imm8 arm. -/
theorem step_shift_cl (k : ShiftKind) (sz : Size) (r : GPR) (len : Nat) (s : Cpu) :
    step ⟨.shift k sz (.reg r) .cl, len⟩ s = step ⟨.shift k sz (.reg r) (.imm8 ((s.getReg .b .rcx).setWidth 8)), len⟩ s := by
  rfl

/-- The shift kinds on a quadword. -/
def shW : ShiftKind → W → Nat → W
  | .shl, x, n => x <<< n
  | .shr, x, n => x >>> n
  | .sar, x, n => x.sshiftRight n

/-- **stepP_shift_cl.** `shl/shr/sar q r, cl`: r := `shW k r n`, n the masked CL count; memory untouched; both count branches. -/
theorem stepP_shift_cl {C : Ctx3} {p : Program} {s : Cpu} {k : ShiftKind} {r : GPR} {l : List AI}
    (hs : s.stopped = false) (hc : CodeAt C p s.rip (.op (.shift k .q (.reg r) .cl) :: l)) :
    (stepP p s).stopped = false ∧ (stepP p s).rip = nxt C s.rip (.op (.shift k .q (.reg r) .cl)) ∧ (stepP p s).mem = s.mem ∧
      (stepP p s).regs = s.regs.set r (shW k (s.regs.get r) (Flags.shiftCount .q ((s.getReg .b .rcx).setWidth 8))) := by
  rw [stepP_of_at hs (codeAt_head hc)]
  simp only [AI.toInstr]
  rw [step_shift_cl]
  by_cases hn : Flags.shiftCount .q ((s.getReg .b .rcx).setWidth 8) = 0
  · rw [step_shift_reg_zero k .q r _ (live_of hs) hn, hn]
    cases k <;> refine ⟨hs, ?_, ?_, ?_⟩ <;> simp [Value.writeView, Cpu.getReg, nxt, AI.size, shW, sar_q,
      BitVec.shiftLeft_zero, BitVec.ushiftRight_zero]
  · rw [step_shift_reg_nonzero k .q r _ (live_of hs) hn]
    cases k <;> refine ⟨hs, ?_, ?_, ?_⟩ <;> simp [Value.writeView, Cpu.getReg, nxt, AI.size, shW, sar_q]

/-- **cl_count.** The masked CL count is rcx itself when rcx is below 64. -/
theorem cl_count (s : Cpu) (h : (s.regs.get .rcx).toNat < 64) :
    Flags.shiftCount .q ((s.getReg .b .rcx).setWidth 8) = (s.regs.get .rcx).toNat := by
  have hg : s.getReg .b .rcx = Value.trunc .b (s.regs.get .rcx) := rfl
  have hm : (Size.mask .b).toNat = 2 ^ 8 - 1 := by decide
  have h8 : (2 : Nat) ^ 8 = 256 := by decide
  rw [hg]
  simp only [Flags.shiftCount, Value.trunc, BitVec.toNat_setWidth, BitVec.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod]
  rw [h8]
  omega

/-! ## The amount check -/

/-- `.ae` after `cmp`: x86lean's CF is the unsigned borrow, negated. -/
theorem cc_ae_sub (x y : W) (f : Flags) : Cc.eval .ae (Flags.sub .q x y f) = !decide (x.toNat < y.toNat) := by
  have := cc_b_sub x y f
  simp only [Cc.eval] at this ⊢
  rw [this]

/-- `cmp q r, imm v; jcc cc FAULT`, from any state: two steps; flags and rip move, nothing else; at FAULT when cc holds. -/
theorem guard_run {C : Ctx3} {p : Program} {s : Cpu} {r : GPR} {v : W} {cc : Cc} {rest : List AI}
    (hs : s.stopped = false) (hF : canonical C.fault = true)
    (hc : CodeAt C p s.rip (.op (.bin .cmp .q (.reg r) (.imm v)) :: .jccA cc C.fault :: rest)) :
    (runP p 2 s).stopped = false ∧ (runP p 2 s).mem = s.mem ∧ (runP p 2 s).regs = s.regs ∧
      (runP p 2 s).rip = if Cc.eval cc (Flags.sub .q (s.regs.get r) v s.flags) then C.fault
        else s.rip + BitVec.ofNat 64 (bytes C [.op (.bin .cmp .q (.reg r) (.imm v)), .jccA cc C.fault]) := by
  have e1 := stepP_cmp_ri hs hc
  set s1 := stepP p s with hs1
  have h1 : s1.stopped = false := by rw [e1]; exact hs
  have c1 : CodeAt C p s1.rip (.jccA cc C.fault :: rest) := by rw [e1]; exact codeAt_tail hc
  have e2 := stepP_jccA h1 c1 hF
  have f1 : s1.flags = Flags.sub .q (s.regs.get r) v s.flags := by rw [e1]
  have r1 : s1.rip = nxt C s.rip (.op (.bin .cmp .q (.reg r) (.imm v))) := by rw [e1]
  have hrun : runP p 2 s = stepP p s1 := rfl
  rw [hrun, e2]
  refine ⟨h1, by rw [e1], by rw [e1], ?_⟩
  show (if Cc.eval cc s1.flags then C.fault else s1.rip + 6) = _
  rw [f1, r1]
  by_cases hb : Cc.eval cc (Flags.sub .q (s.regs.get r) v s.flags) = true
  · rw [if_pos hb, if_pos hb]
  · rw [if_neg hb, if_neg hb]
    simp only [nxt, bytes_cons, bytes_nil, AI.size, ofNat_add64, BitVec.add_assoc, Nat.add_zero]
    all_goals rfl

/-- **shGuard_run.** From any state whose rcx is a word zero-extended at w: two steps reach the instruction after the check when
    the amount is below w, and FAULT otherwise; memory and registers are unchanged. The compare reads the raw word, so the
    representation invariant is what makes its test the source's. -/
theorem shGuard_run {C : Ctx3} {p : Program} {s : Cpu} {w : VIRL2.Width} {rest : List AI}
    (hs : s.stopped = false) (hF : canonical C.fault = true) (hc : CodeAt C p s.rip (shGuard C w ++ rest))
    (hy : ((s.regs.get .rcx).setWidth w.n).setWidth 64 = s.regs.get .rcx) :
    (runP p 2 s).stopped = false ∧ (runP p 2 s).mem = s.mem ∧ (runP p 2 s).regs = s.regs ∧
      (runP p 2 s).rip = if ((s.regs.get .rcx).setWidth w.n).toNat < w.n then
        s.rip + BitVec.ofNat 64 (bytes C (shGuard C w)) else C.fault := by
  have hc' := hc
  simp only [shGuard, List.cons_append, List.nil_append] at hc'
  obtain ⟨h1, h2, h3, h4⟩ := guard_run hs hF hc'
  refine ⟨h1, h2, h3, ?_⟩
  have hw : (BitVec.ofNat 64 w.n).toNat = w.n := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (width_le w) (by decide))
  rw [h4, cc_ae_sub, hw, canon_toNat (width_le w) hy]
  by_cases hb : ((s.regs.get .rcx).setWidth w.n).toNat < w.n
  · have hd : (!decide (((s.regs.get .rcx).setWidth w.n).toNat < w.n)) = false := by
      rw [decide_eq_true hb]; rfl
    rw [hd, if_pos hb]; rfl
  · have hd : (!decide (((s.regs.get .rcx).setWidth w.n).toNat < w.n)) = true := by
      rw [decide_eq_false hb]; rfl
    rw [hd, if_neg hb]; rfl

/-! ## `shl` (Addendum 23) -/

theorem apply_shl (w : VIRL2.Width) (a b : BitVec w.n) :
    (VIRL2.MOp.chk .shl w).apply [.bits w a, .bits w b] = if b.toNat < w.n then some (.bits w (a <<< b.toNat)) else none := by
  by_cases h : b.toNat < w.n <;> simp [VIRL2.MOp.apply, VIRL2.Const.asBits, VIRL2.Chk.ap, h]

/-- **opSim_shl.** `ld rdx s0; ld rcx s1; shGuard; shl q rdx, cl; zx w` computes `chk shl w`: FAULT when the amount is not below
    w (the invariant on the amount), else the shift of ANY operand word (`zx_shl`). -/
theorem opSim_shl (C : Ctx3) (p : Program) (w : VIRL2.Width) (hF : canonical C.fault = true) : OpSim C p (.chk .shl w) := by
  intro xs cs u rest hd hcan hu hc hxs
  obtain ⟨x, y, rfl, rfl⟩ := decWL_bin hd
  simp only [List.map_cons, List.map_nil, encW, List.cons.injEq, and_true] at hcan
  obtain ⟨_, hcy⟩ := hcan
  have hx : rd u.mem (u.regs.get .r14 + slot 0) = x := by simpa using hxs 0 (by simp)
  have hy : rd u.mem (u.regs.get .r14 + slot 1) = y := by simpa using hxs 1 (by simp)
  have c0 : CodeAt C p u.rip (ld .rdx .r14 (slot 0) :: ld .rcx .r14 (slot 1) :: (shGuard C w ++
      (.op (.shift .shl .q (.reg .rdx) .cl) :: (zx w ++ rest)))) := by
    simpa [mopCode, chkCode, ldDC, List.append_assoc] using hc
  have e1 := stepP_ld hu c0
  set u1 := stepP p u
  have h1 : u1.stopped = false := by rw [e1]; exact hu
  have c1 : CodeAt C p u1.rip (ld .rcx .r14 (slot 1) :: (shGuard C w ++
      (.op (.shift .shl .q (.reg .rdx) .cl) :: (zx w ++ rest)))) := by rw [e1]; exact codeAt_tail c0
  have e2 := stepP_ld h1 c1
  set u2 := stepP p u1
  have h2 : u2.stopped = false := by rw [e2]; exact h1
  have c2 : CodeAt C p u2.rip (shGuard C w ++ (.op (.shift .shl .q (.reg .rdx) .cl) :: (zx w ++ rest))) := by
    rw [e2]; exact codeAt_tail c1
  have rdx2 : u2.regs.get .rdx = x := by rw [e2, e1]; simp [hx]
  have rcx2 : u2.regs.get .rcx = y := by rw [e2]; simp [e1, hy]
  have mem2 : u2.mem = u.mem := by rw [e2, e1]
  have reg2 : ∀ r, r ≠ .rcx → r ≠ .rdx → u2.regs.get r = u.regs.get r := by
    intro r hc' hd'; rw [e2, e1]; simp [Regs.get_set_ne _ _ _ _ (Ne.symm hc'), Regs.get_set_ne _ _ _ _ (Ne.symm hd')]
  have hy2 : ((u2.regs.get .rcx).setWidth w.n).setWidth 64 = u2.regs.get .rcx := by rw [rcx2]; exact hcy
  obtain ⟨g1, g2, g3, g4⟩ := shGuard_run h2 hF c2 hy2
  have hrun : runP p 2 u = u2 := rfl
  set u4 := runP p 2 u2 with hu4
  rw [rcx2] at g4
  have rdx4 : u4.regs.get .rdx = x := by rw [g3, rdx2]
  have rcx4 : u4.regs.get .rcx = y := by rw [g3, rcx2]
  by_cases hb : (y.setWidth w.n).toNat < w.n
  · rw [if_pos hb] at g4
    have c4 : CodeAt C p u4.rip (.op (.shift .shl .q (.reg .rdx) .cl) :: (zx w ++ rest)) := by
      rw [g4]; exact codeAt_right c2
    obtain ⟨s5, rip5, m5, r5⟩ := stepP_shift_cl g1 c4
    set u5 := stepP p u4 with hu5
    have hyN : y.toNat < 64 := by rw [canon_toNat (width_le w) hcy]; have := width_le w; omega
    have cnt : Flags.shiftCount .q ((u4.getReg .b .rcx).setWidth 8) = (y.setWidth w.n).toNat := by
      rw [cl_count u4 (by rw [rcx4]; exact hyN), rcx4, canon_toNat (width_le w) hcy]
    have c5 : CodeAt C p u5.rip (zx w ++ rest) := by rw [rip5]; exact codeAt_tail c4
    obtain ⟨n6, u6, hr6, hs6, hrip6, hm6, hrdx6, hreg6⟩ := zx_run s5 c5
    refine ⟨5 + n6, u6, by rw [runP_add, show runP p 5 u = u5 from rfl, hr6], hs6, by rw [hm6, m5, g2, mem2], ?_, ?_⟩
    · intro r ha hc' hd'
      rw [hreg6 r hc' hd', r5, Regs.get_set_ne _ _ _ _ (Ne.symm hd'), g3]; exact reg2 r hc' hd'
    · simp only [apply_shl, if_pos hb]
      refine ⟨?_, ?_⟩
      · rw [hrip6, rip5, g4, e2, e1]
        simp only [mopCode, chkCode, ldDC, nxt, ld, bytes_append, bytes_cons, bytes_nil, AI.size, ofNat_add64,
          BitVec.add_assoc, Nat.add_zero]
      · rw [hrdx6, r5, Regs.get_set_same, rdx4, cnt]
        simp only [shW]
        rw [zx_shl (width_le w)]; rfl
  · rw [if_neg hb] at g4
    refine ⟨2 + 2, u4, by rw [runP_add, hrun], g1, by rw [g2, mem2], ?_, ?_⟩
    · intro r ha hc' hd'; rw [g3]; exact reg2 r hc' hd'
    · simp only [apply_shl, if_neg hb]
      exact g4

/-! ## Every accepted class meets its contract -/

/-- Every accepted class meets its contract (Addenda 18–23: `s3ok` names exactly the classes proved here and in SimMop). The
    faulting operators' jumps need `canonical C.fault`, which Step3 passes from `StepEnv`. -/
theorem opSim_of_s3ok (C : Ctx3) (p : Program) (hF : canonical C.fault = true) (q : VIRL2.MOp) (hq : s3ok q = true) :
    OpSim C p q := by
  cases q with
  | bin o w => exact opSim_bin C p o w
  | un o w => exact opSim_un C p o w
  | trunc pr => exact opSim_trunc C p pr
  | ofInt w => exact opSim_ofInt C p w
  | sext pr => exact opSim_sext C p pr
  | toIntS w => exact opSim_toIntS C p w
  | zext pr => exact opSim_zext C p pr
  | toIntU v => exact opSim_toIntU C p v
  | cmp o w => exact opSim_cmp C p o w
  | chk o w =>
    cases o with
    | shl => exact opSim_shl C p w hF
    | _ => simp [s3ok] at hq

end S3
