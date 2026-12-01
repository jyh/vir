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

/-! ## One shift run for the three (Addendum 24) -/

/-- From ANY state, `pre` maps rdx by f and keeps every other register; memory untouched. -/
def RdxRun (C : Ctx3) (p : Program) (pre : List AI) (f : W → W) : Prop :=
  ∀ (u : Cpu) (rest : List AI), u.stopped = false → CodeAt C p u.rip (pre ++ rest) →
    ∃ n v, runP p n u = v ∧ v.stopped = false ∧ v.rip = u.rip + BitVec.ofNat 64 (bytes C pre) ∧ v.mem = u.mem ∧
      v.regs.get .rdx = f (u.regs.get .rdx) ∧ ∀ r, r ≠ .rdx → v.regs.get r = u.regs.get r

theorem rdxRun_nil (C : Ctx3) (p : Program) : RdxRun C p [] id :=
  fun u _ hu _ => ⟨0, u, rfl, hu, by simp [bytes_nil], rfl, rfl, fun _ _ => rfl⟩

theorem rdxRun_sx (C : Ctx3) (p : Program) (w : VIRL2.Width) : RdxRun C p (sx w .rdx) (sxW w.n) := by
  intro u rest hu hc
  obtain ⟨n, v, hr, hs, hrip, hm, hrdx, hreg⟩ := sx_run hu hc
  exact ⟨n, v, hr, hs, hrip, hm, hrdx, hreg⟩

theorem apply_chk (o : VIRL2.Chk) (w : VIRL2.Width) (a b : BitVec w.n) :
    (VIRL2.MOp.chk o w).apply [.bits w a, .bits w b] = Option.map (VIRL2.Const.bits w) (o.ap a b) := by
  cases h : o.ap a b <;> simp [VIRL2.MOp.apply, VIRL2.Const.asBits, h]

/-- **opSim_shift.** `ld rdx s0; ld rcx s1; shGuard; pre; SHIFT k q rdx, cl; zx w` meets the contract of `chk o w` when `o.ap`
    faults exactly at an amount not below w, and otherwise answers `zxW w (shW k (f x) amount)` on a zero-extended first operand.
    The amount is read raw by the check and by CL, so the invariant on it is used here for every shift. -/
theorem opSim_shift {C : Ctx3} {p : Program} {o : VIRL2.Chk} {w : VIRL2.Width} {k : ShiftKind} {pre : List AI}
    {f : W → W} (hF : canonical C.fault = true)
    (hcode : mopCode C (.chk o w) = ldDC ++ (shGuard C w ++ (pre ++ (.op (.shift k .q (.reg .rdx) .cl) :: zx w))))
    (hpre : RdxRun C p pre f) (hnone : ∀ a b : BitVec w.n, ¬ b.toNat < w.n → o.ap a b = none)
    (hsome : ∀ (x : W) (b : BitVec w.n), (x.setWidth w.n).setWidth 64 = x → b.toNat < w.n →
      ∃ r, o.ap (x.setWidth w.n) b = some r ∧ rep r = zxW w.n (shW k (f x) b.toNat)) :
    OpSim C p (.chk o w) := by
  intro xs cs u rest hd hcan hu hc hxs
  obtain ⟨x, y, rfl, rfl⟩ := decWL_bin hd
  simp only [List.map_cons, List.map_nil, encW, List.cons.injEq, and_true] at hcan
  obtain ⟨hcx, hcy⟩ := hcan
  have hx : rd u.mem (u.regs.get .r14 + slot 0) = x := by simpa using hxs 0 (by simp)
  have hy : rd u.mem (u.regs.get .r14 + slot 1) = y := by simpa using hxs 1 (by simp)
  have c0 : CodeAt C p u.rip (ld .rdx .r14 (slot 0) :: ld .rcx .r14 (slot 1) :: (shGuard C w ++ (pre ++
      (.op (.shift k .q (.reg .rdx) .cl) :: (zx w ++ rest))))) := by
    rw [hcode] at hc; simpa [ldDC, List.append_assoc] using hc
  have e1 := stepP_ld hu c0
  set u1 := stepP p u
  have h1 : u1.stopped = false := by rw [e1]; exact hu
  have c1 : CodeAt C p u1.rip (ld .rcx .r14 (slot 1) :: (shGuard C w ++ (pre ++
      (.op (.shift k .q (.reg .rdx) .cl) :: (zx w ++ rest))))) := by rw [e1]; exact codeAt_tail c0
  have e2 := stepP_ld h1 c1
  set u2 := stepP p u1
  have h2 : u2.stopped = false := by rw [e2]; exact h1
  have c2 : CodeAt C p u2.rip (shGuard C w ++ (pre ++ (.op (.shift k .q (.reg .rdx) .cl) :: (zx w ++ rest)))) := by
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
  by_cases hb : (y.setWidth w.n).toNat < w.n
  · rw [if_pos hb] at g4
    have c4 : CodeAt C p u4.rip (pre ++ (.op (.shift k .q (.reg .rdx) .cl) :: (zx w ++ rest))) := by
      rw [g4]; exact codeAt_right c2
    obtain ⟨n5, u5, hr5, hs5, hrip5, hm5, hrdx5, hreg5⟩ := hpre u4 _ g1 c4
    have c5 : CodeAt C p u5.rip (.op (.shift k .q (.reg .rdx) .cl) :: (zx w ++ rest)) := by
      rw [hrip5]; exact codeAt_right c4
    obtain ⟨s6, rip6, m6, r6⟩ := stepP_shift_cl hs5 c5
    set u6 := stepP p u5 with hu6
    have rcx5 : u5.regs.get .rcx = y := by rw [hreg5 .rcx (by decide), g3, rcx2]
    have rdx5 : u5.regs.get .rdx = f x := by rw [hrdx5, g3, rdx2]
    have hyN : y.toNat < 64 := by rw [canon_toNat (width_le w) hcy]; have := width_le w; omega
    have cnt : Flags.shiftCount .q ((u5.getReg .b .rcx).setWidth 8) = (y.setWidth w.n).toNat := by
      rw [cl_count u5 (by rw [rcx5]; exact hyN), rcx5, canon_toNat (width_le w) hcy]
    have c6 : CodeAt C p u6.rip (zx w ++ rest) := by rw [rip6]; exact codeAt_tail c5
    obtain ⟨n7, u7, hr7, hs7, hrip7, hm7, hrdx7, hreg7⟩ := zx_run s6 c6
    obtain ⟨r, hr, hrep⟩ := hsome x (y.setWidth w.n) hcx hb
    refine ⟨2 + 2 + n5 + 1 + n7, u7, ?_, hs7, by rw [hm7, m6, hm5, g2, mem2], ?_, ?_⟩
    · rw [runP_add, runP_add, runP_add, runP_add, hrun, ← hu4, hr5, show runP p 1 u5 = u6 from rfl, hr7]
    · intro r' ha hc' hd'
      rw [hreg7 r' hc' hd', r6, Regs.get_set_ne _ _ _ _ (Ne.symm hd'), hreg5 r' hd', g3]; exact reg2 r' hc' hd'
    · simp only [apply_chk, hr, Option.map_some]
      refine ⟨?_, ?_⟩
      · rw [hrip7, rip6, hrip5, g4, e2, e1, hcode]
        simp only [ldDC, nxt, ld, bytes_append, bytes_cons, bytes_nil, AI.size, ofNat_add64, BitVec.add_assoc,
          Nat.add_zero]
      · rw [hrdx7, r6, Regs.get_set_same, rdx5, cnt, ← hrep]; rfl
  · rw [if_neg hb] at g4
    refine ⟨2 + 2, u4, by rw [runP_add, hrun], g1, by rw [g2, mem2], ?_, ?_⟩
    · intro r ha hc' hd'; rw [g3]; exact reg2 r hc' hd'
    · simp only [apply_chk, hnone (x.setWidth w.n) (y.setWidth w.n) hb, Option.map_none]
      exact g4

/-! ## `shl` (Addendum 23, re-derived from `opSim_shift` by Addendum 24) -/

/-- **opSim_shl.** `ld rdx s0; ld rcx s1; shGuard; shl q rdx, cl; zx w` computes `chk shl w`: FAULT when the amount is not below
    w (the invariant on the amount), else the shift of ANY operand word (`zx_shl`). -/
theorem opSim_shl (C : Ctx3) (p : Program) (w : VIRL2.Width) (hF : canonical C.fault = true) : OpSim C p (.chk .shl w) :=
  opSim_shift (k := .shl) (pre := []) (f := id) hF (by simp [mopCode, chkCode, List.append_assoc]) (rdxRun_nil C p)
    (fun a b hb => by simp [VIRL2.Chk.ap, hb])
    (fun x b _ hb => ⟨(x.setWidth w.n) <<< b.toNat, by simp [VIRL2.Chk.ap, hb], (zx_shl (width_le w) x b.toNat).symm⟩)

/-! ## `lshr` (Addendum 24) -/

/-- **opSim_lshr.** `ld rdx s0; ld rcx s1; shGuard; shr q rdx, cl; zx w` computes `chk lshr w`: FAULT as `shl`; else the shift of
    the first operand, which the invariant makes ZERO-EXTENDED (`zx_lshr`). -/
theorem opSim_lshr (C : Ctx3) (p : Program) (w : VIRL2.Width) (hF : canonical C.fault = true) : OpSim C p (.chk .lshr w) :=
  opSim_shift (k := .shr) (pre := []) (f := id) hF (by simp [mopCode, chkCode, List.append_assoc]) (rdxRun_nil C p)
    (fun a b hb => by simp [VIRL2.Chk.ap, hb])
    (fun x b hx hb => ⟨(x.setWidth w.n) >>> b.toNat, by simp [VIRL2.Chk.ap, hb], (zx_lshr (width_le w) x hx b.toNat).symm⟩)

/-! ## `ashr` (Addendum 25) -/

/-- **opSim_ashr.** `ld rdx s0; ld rcx s1; shGuard; sx w rdx; sar q rdx, cl; zx w` computes `chk ashr w`: FAULT as `shl`; else
    the arithmetic shift of ANY operand word, its sign copied by `sx` (`zx_ashr`). -/
theorem opSim_ashr (C : Ctx3) (p : Program) (w : VIRL2.Width) (hF : canonical C.fault = true) : OpSim C p (.chk .ashr w) :=
  opSim_shift (k := .sar) (pre := sx w .rdx) (f := sxW w.n) hF (by simp [mopCode, chkCode, List.append_assoc])
    (rdxRun_sx C p w)
    (fun a b hb => by simp [VIRL2.Chk.ap, hb])
    (fun x b _ hb => ⟨(x.setWidth w.n).sshiftRight b.toNat, by simp [VIRL2.Chk.ap, hb],
      (zx_ashr (width_pos w) (width_le w) x b.toNat).symm⟩)

/-! ## `udiv` and `urem` (Addendum 26) -/

/-- `divPre` restates the shared part; the emitted lists are those at 766f987. -/
theorem chkCode_divs (C : Ctx3) (w : VIRL2.Width) :
    chkCode C w .udiv = ldAC ++ [.op (.bin .test .q (.reg .rcx) (.reg .rcx)), .jccA .e C.fault, movi .rdx 0,
      .op (.muldiv .div .q (.reg .rcx)), movr .rdx .rax] ∧
    chkCode C w .urem = ldAC ++ [.op (.bin .test .q (.reg .rcx) (.reg .rcx)), .jccA .e C.fault, movi .rdx 0,
      .op (.muldiv .div .q (.reg .rcx))] := by
  refine ⟨?_, ?_⟩ <;> simp [chkCode, divPre]

/-- `.e` after `test r, r`: the word is zero. -/
theorem cc_e_logic (x : W) (af : Bool) (f : Flags) : Cc.eval .e (Flags.logic .q (x &&& x) af f) = decide (x = 0) := by
  simp [Cc.eval, Flags.logic, Flags.fromResult, Value.isZero]
  rw [Bool.eq_iff_iff]; simp

/-- `test q r, r; jcc cc FAULT`, from any state: two steps; flags, oracle and rip move, nothing else; at FAULT when cc holds. -/
theorem tguard_run {C : Ctx3} {p : Program} {s : Cpu} {r : GPR} {cc : Cc} {rest : List AI}
    (hs : s.stopped = false) (hF : canonical C.fault = true)
    (hc : CodeAt C p s.rip (.op (.bin .test .q (.reg r) (.reg r)) :: .jccA cc C.fault :: rest)) :
    (runP p 2 s).stopped = false ∧ (runP p 2 s).mem = s.mem ∧ (runP p 2 s).regs = s.regs ∧
      (runP p 2 s).rip = if Cc.eval cc (Flags.logic .q (s.regs.get r &&& s.regs.get r) (s.oracle.bits s.oracle.cursor) s.flags)
        then C.fault else s.rip + BitVec.ofNat 64 (bytes C [.op (.bin .test .q (.reg r) (.reg r)), .jccA cc C.fault]) := by
  have e1 := stepP_test_rr hs hc
  set s1 := stepP p s with hs1
  have h1 : s1.stopped = false := by rw [e1]; exact hs
  have c1 : CodeAt C p s1.rip (.jccA cc C.fault :: rest) := by rw [e1]; exact codeAt_tail hc
  have e2 := stepP_jccA h1 c1 hF
  have f1 : s1.flags = Flags.logic .q (s.regs.get r &&& s.regs.get r) (s.oracle.bits s.oracle.cursor) s.flags := by rw [e1]
  have r1 : s1.rip = nxt C s.rip (.op (.bin .test .q (.reg r) (.reg r))) := by rw [e1]
  have hrun : runP p 2 s = stepP p s1 := rfl
  rw [hrun, e2]
  refine ⟨h1, by rw [e1], by rw [e1], ?_⟩
  show (if Cc.eval cc s1.flags then C.fault else s1.rip + 6) = _
  rw [f1, r1]
  by_cases hb : Cc.eval cc (Flags.logic .q (s.regs.get r &&& s.regs.get r) (s.oracle.bits s.oracle.cursor) s.flags) = true
  · rw [if_pos hb, if_pos hb]
  · rw [if_neg hb, if_neg hb]
    simp only [nxt, bytes_cons, bytes_nil, AI.size, ofNat_add64, BitVec.add_assoc, Nat.add_zero]
    all_goals rfl

/-- x86lean's `divPairU` at quadword width with a zero high half and a non-zero divisor answers. -/
theorem divPairU_q (z x y : W) (hz : z = 0) (hy : y ≠ 0) :
    Value.divPairU .q z x y = some (BitVec.ofNat 64 (x.toNat / y.toNat), BitVec.ofNat 64 (x.toNat % y.toNat)) := by
  subst hz
  have hy' : y.toNat ≠ 0 := fun e => hy (BitVec.eq_of_toNat_eq (by simpa using e))
  have hq : x.toNat / y.toNat < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) x.isLt
  have hu : ∀ v : W, Value.uval .q v = v.toNat := fun v => by simp [Value.uval]
  unfold Value.divPairU
  simp only [Value.dividendU, hu]
  split
  · rename_i h; exact absurd (by simpa using h) hy'
  · split
    · rename_i h; exact absurd h (Nat.not_le.mpr (by simpa [Size.bits] using hq))
    · simp

/-- **stepP_div_q.** `div q rcx` with rdx = 0 and rcx ≠ 0: rax := the quotient, rdx := the remainder; memory untouched. x86lean
    states only the refusal law and the refused frame for `div`; this is `step` unfolded where `divPairU` answers. -/
theorem stepP_div_q {C : Ctx3} {p : Program} {s : Cpu} {l : List AI} (hs : s.stopped = false)
    (hc : CodeAt C p s.rip (.op (.muldiv .div .q (.reg .rcx)) :: l)) (hz : s.regs.get .rdx = 0)
    (hy : s.regs.get .rcx ≠ 0) :
    (stepP p s).stopped = false ∧ (stepP p s).rip = nxt C s.rip (.op (.muldiv .div .q (.reg .rcx))) ∧
      (stepP p s).mem = s.mem ∧
      (stepP p s).regs = (s.regs.set .rax (BitVec.ofNat 64 ((s.regs.get .rax).toNat / (s.regs.get .rcx).toNat))).set .rdx
        (BitVec.ofNat 64 ((s.regs.get .rax).toNat % (s.regs.get .rcx).toNat)) := by
  have hL := live_of hs
  have hd := divPairU_q (s.regs.get .rdx) (s.regs.get .rax) (s.regs.get .rcx) hz hy
  rw [stepP_of_at hs (codeAt_head hc)]
  simp only [AI.toInstr]
  simp [step, hL, hd, Cpu.getReg, Cpu.readOperand, Cpu.mdHi, Cpu.undefBit, Oracle.draw, Cpu.setFlags,
    Cpu.setMdPair, Cpu.setReg, Cpu.setRip, Value.writeView, nxt, AI.size, Cpu.stopped]

/-- **divPre_run.** From any state with rax = x and rcx = y: at FAULT after 2 steps when y = 0, nothing changed but flags;
    otherwise after 4 steps rax and rdx hold x / y and x % y, and every other register is kept. -/
theorem divPre_run {C : Ctx3} {p : Program} {s : Cpu} {rest : List AI} (hs : s.stopped = false)
    (hF : canonical C.fault = true) (hc : CodeAt C p s.rip (divPre C ++ rest)) :
    ∃ n v, runP p n s = v ∧ v.stopped = false ∧ v.mem = s.mem ∧
      (s.regs.get .rcx = 0 → v.rip = C.fault ∧ v.regs = s.regs) ∧
      (s.regs.get .rcx ≠ 0 → v.rip = s.rip + BitVec.ofNat 64 (bytes C (divPre C)) ∧
        v.regs.get .rax = BitVec.ofNat 64 ((s.regs.get .rax).toNat / (s.regs.get .rcx).toNat) ∧
        v.regs.get .rdx = BitVec.ofNat 64 ((s.regs.get .rax).toNat % (s.regs.get .rcx).toNat) ∧
        ∀ r, r ≠ .rax → r ≠ .rdx → v.regs.get r = s.regs.get r) := by
  have hc' := hc
  simp only [divPre, List.cons_append, List.nil_append] at hc'
  obtain ⟨g1, g2, g3, g4⟩ := tguard_run hs hF hc'
  rw [cc_e_logic] at g4
  by_cases hy : s.regs.get .rcx = 0
  · refine ⟨2, runP p 2 s, rfl, g1, g2, fun _ => ⟨?_, g3⟩, fun h => absurd hy h⟩
    rw [g4, if_pos (by simpa using hy)]
  · set u2 := runP p 2 s with hu2
    have g4' : u2.rip = s.rip + BitVec.ofNat 64 (bytes C [.op (.bin .test .q (.reg .rcx) (.reg .rcx)), .jccA .e C.fault]) := by
      rw [g4, if_neg (by simpa using hy)]
    have c2 := codeAt_right (a := [.op (.bin .test .q (.reg .rcx) (.reg .rcx)), .jccA .e C.fault]) hc'
    rw [← g4'] at c2
    have e3 := stepP_movi g1 c2
    set u3 := stepP p u2 with hu3
    have h3 : u3.stopped = false := by rw [e3]; exact g1
    -- Addendum 26: the dividend's high half is zero when the `div` runs.
    have hz : u3.regs.get .rdx = 0 := by rw [e3]; simp
    have rax3 : u3.regs.get .rax = s.regs.get .rax := by rw [e3]; simp [g3]
    have rcx3 : u3.regs.get .rcx = s.regs.get .rcx := by rw [e3]; simp [g3]
    have c3 : CodeAt C p u3.rip (.op (.muldiv .div .q (.reg .rcx)) :: rest) := by rw [e3]; exact codeAt_tail c2
    obtain ⟨s4, rip4, m4, r4⟩ := stepP_div_q h3 c3 hz (by rw [rcx3]; exact hy)
    refine ⟨4, stepP p u3, rfl, s4, by rw [m4, e3]; exact g2, fun h => absurd h hy, fun _ => ⟨?_, ?_, ?_, ?_⟩⟩
    · rw [rip4, e3, g4']
      simp only [divPre, nxt, movi, bytes_cons, bytes_nil, AI.size, ofNat_add64, BitVec.add_assoc, Nat.add_zero]
    · rw [r4]; simp [rax3, rcx3]
    · rw [r4]; simp [rax3, rcx3]
    · intro r ha hd
      rw [r4, Regs.get_set_ne _ _ _ _ (Ne.symm hd), Regs.get_set_ne _ _ _ _ (Ne.symm ha), e3]
      simp [Regs.get_set_ne _ _ _ _ (Ne.symm hd), g3]

/-- From ANY state, `post` leaves `g rax rdx` in rdx and keeps every other register; memory untouched. -/
def QRRun (C : Ctx3) (p : Program) (post : List AI) (g : W → W → W) : Prop :=
  ∀ (u : Cpu) (rest : List AI), u.stopped = false → CodeAt C p u.rip (post ++ rest) →
    ∃ n v, runP p n u = v ∧ v.stopped = false ∧ v.rip = u.rip + BitVec.ofNat 64 (bytes C post) ∧ v.mem = u.mem ∧
      v.regs.get .rdx = g (u.regs.get .rax) (u.regs.get .rdx) ∧ ∀ r, r ≠ .rdx → v.regs.get r = u.regs.get r

theorem qrRun_nil (C : Ctx3) (p : Program) : QRRun C p [] (fun _ r => r) :=
  fun u _ hu _ => ⟨0, u, rfl, hu, by simp [bytes_nil], rfl, rfl, fun _ _ => rfl⟩

theorem qrRun_mov (C : Ctx3) (p : Program) : QRRun C p [movr .rdx .rax] (fun q _ => q) := by
  intro u rest hu hc
  have e := stepP_mov_rr (r := .rdx) (r' := .rax) (l := rest) hu (by simpa [movr] using hc)
  refine ⟨1, stepP p u, rfl, by rw [e]; exact hu, ?_, by rw [e], by rw [e]; simp, ?_⟩
  · rw [e]; simp only [movr, nxt, bytes_cons, bytes_nil, Nat.add_zero]
  · intro r hr; rw [e]; simp [Regs.get_set_ne _ _ _ _ (Ne.symm hr)]

/-- **opSim_divu.** `ld rax s0; ld rcx s1; divPre; post` meets the contract of `chk o w` when `o.ap` faults at a zero divisor
    and otherwise answers `g quotient remainder` on zero-extended operands. Both operands are read raw by the division, so the
    invariant on both is used. -/
theorem opSim_divu {C : Ctx3} {p : Program} {o : VIRL2.Chk} {w : VIRL2.Width} {post : List AI} {g : W → W → W}
    (hF : canonical C.fault = true) (hcode : mopCode C (.chk o w) = ldAC ++ (divPre C ++ post)) (hpost : QRRun C p post g)
    (hnone : ∀ a : BitVec w.n, o.ap a 0 = none)
    (hsome : ∀ x y : W, (x.setWidth w.n).setWidth 64 = x → (y.setWidth w.n).setWidth 64 = y → y ≠ 0 →
      ∃ r, o.ap (x.setWidth w.n) (y.setWidth w.n) = some r ∧
        rep r = g (BitVec.ofNat 64 (x.toNat / y.toNat)) (BitVec.ofNat 64 (x.toNat % y.toNat))) :
    OpSim C p (.chk o w) := by
  intro xs cs u rest hd hcan hu hc hxs
  obtain ⟨x, y, rfl, rfl⟩ := decWL_bin hd
  simp only [List.map_cons, List.map_nil, encW, List.cons.injEq, and_true] at hcan
  obtain ⟨hcx, hcy⟩ := hcan
  have hx : rd u.mem (u.regs.get .r14 + slot 0) = x := by simpa using hxs 0 (by simp)
  have hy : rd u.mem (u.regs.get .r14 + slot 1) = y := by simpa using hxs 1 (by simp)
  have c0 : CodeAt C p u.rip (ld .rax .r14 (slot 0) :: ld .rcx .r14 (slot 1) :: (divPre C ++ (post ++ rest))) := by
    rw [hcode] at hc; simpa [ldAC, List.append_assoc] using hc
  have e1 := stepP_ld hu c0
  set u1 := stepP p u
  have h1 : u1.stopped = false := by rw [e1]; exact hu
  have c1 : CodeAt C p u1.rip (ld .rcx .r14 (slot 1) :: (divPre C ++ (post ++ rest))) := by rw [e1]; exact codeAt_tail c0
  have e2 := stepP_ld h1 c1
  set u2 := stepP p u1
  have h2 : u2.stopped = false := by rw [e2]; exact h1
  have c2 : CodeAt C p u2.rip (divPre C ++ (post ++ rest)) := by rw [e2]; exact codeAt_tail c1
  have rax2 : u2.regs.get .rax = x := by rw [e2, e1]; simp [hx]
  have rcx2 : u2.regs.get .rcx = y := by rw [e2]; simp [e1, hy]
  have mem2 : u2.mem = u.mem := by rw [e2, e1]
  have reg2 : ∀ r, r ≠ .rax → r ≠ .rcx → u2.regs.get r = u.regs.get r := by
    intro r ha hc'; rw [e2, e1]; simp [Regs.get_set_ne _ _ _ _ (Ne.symm ha), Regs.get_set_ne _ _ _ _ (Ne.symm hc')]
  obtain ⟨n3, v3, hr3, hs3, hm3, hz3, hnz3⟩ := divPre_run h2 hF c2
  have hrun2 : runP p 2 u = u2 := rfl
  by_cases hy0 : y = 0
  · obtain ⟨hrip3, hregs3⟩ := hz3 (by rw [rcx2]; exact hy0)
    refine ⟨2 + n3, v3, by rw [runP_add, hrun2, hr3], hs3, by rw [hm3, mem2], ?_, ?_⟩
    · intro r ha hc' _; rw [hregs3]; exact reg2 r ha hc'
    · have hb0 : y.setWidth w.n = 0 := (canon_zero hcy).mp hy0
      simp only [apply_chk, hb0, hnone, Option.map_none]
      exact hrip3
  · obtain ⟨hrip3, hrax3, hrdx3, hreg3⟩ := hnz3 (by rw [rcx2]; exact hy0)
    have c3 : CodeAt C p v3.rip (post ++ rest) := by rw [hrip3]; exact codeAt_right c2
    obtain ⟨n4, v4, hr4, hs4, hrip4, hm4, hrdx4, hreg4⟩ := hpost v3 rest hs3 c3
    obtain ⟨r, hr, hrep⟩ := hsome x y hcx hcy hy0
    refine ⟨2 + n3 + n4, v4, by rw [runP_add, runP_add, hrun2, hr3, hr4], hs4, by rw [hm4, hm3, mem2], ?_, ?_⟩
    · intro r' ha hc' hd'; rw [hreg4 r' hd', hreg3 r' ha hd']; exact reg2 r' ha hc'
    · simp only [apply_chk, hr, Option.map_some]
      refine ⟨?_, ?_⟩
      · rw [hrip4, hrip3, e2, e1, hcode]
        simp only [ldAC, nxt, ld, bytes_append, bytes_cons, bytes_nil, AI.size, ofNat_add64, BitVec.add_assoc,
          Nat.add_zero]
      · rw [hrdx4, hrax3, hrdx3, rax2, rcx2, ← hrep]; rfl

/-- **opSim_udiv.** `ld rax s0; ld rcx s1; divPre; mov q rdx, rax` computes `chk udiv w` on zero-extended operands. -/
theorem opSim_udiv (C : Ctx3) (p : Program) (w : VIRL2.Width) (hF : canonical C.fault = true) : OpSim C p (.chk .udiv w) :=
  opSim_divu (post := [movr .rdx .rax]) (g := fun q _ => q) hF (by simp [mopCode, chkCode, List.append_assoc])
    (qrRun_mov C p) (fun a => by simp [VIRL2.Chk.ap])
    (fun x y hx hy hy0 => ⟨(x.setWidth w.n) / (y.setWidth w.n), by
      have hb : y.setWidth w.n ≠ 0 := fun h => hy0 ((canon_zero hy).mpr h)
      simp only [VIRL2.Chk.ap]; rw [if_neg hb], (rep_udiv (width_le w) hx hy).symm⟩)

/-- **opSim_urem.** `ld rax s0; ld rcx s1; divPre` computes `chk urem w` on zero-extended operands: the remainder is in rdx. -/
theorem opSim_urem (C : Ctx3) (p : Program) (w : VIRL2.Width) (hF : canonical C.fault = true) : OpSim C p (.chk .urem w) :=
  opSim_divu (post := []) (g := fun _ r => r) hF (by simp [mopCode, chkCode])
    (qrRun_nil C p) (fun a => by simp [VIRL2.Chk.ap])
    (fun x y hx hy hy0 => ⟨(x.setWidth w.n) % (y.setWidth w.n), by
      have hb : y.setWidth w.n ≠ 0 := fun h => hy0 ((canon_zero hy).mpr h)
      simp only [VIRL2.Chk.ap]; rw [if_neg hb], (rep_umod (width_le w) hx hy).symm⟩)

/-! ## `subNuw` and `addNuw` (Addendum 27) -/

/-- `cmp q r, r'; jcc cc FAULT`, from any state: two steps; flags and rip move, nothing else; at FAULT when cc holds. -/
theorem rguard_run {C : Ctx3} {p : Program} {s : Cpu} {r r' : GPR} {cc : Cc} {rest : List AI}
    (hs : s.stopped = false) (hF : canonical C.fault = true)
    (hc : CodeAt C p s.rip (.op (.bin .cmp .q (.reg r) (.reg r')) :: .jccA cc C.fault :: rest)) :
    (runP p 2 s).stopped = false ∧ (runP p 2 s).mem = s.mem ∧ (runP p 2 s).regs = s.regs ∧
      (runP p 2 s).rip = if Cc.eval cc (Flags.sub .q (s.regs.get r) (s.regs.get r') s.flags) then C.fault
        else s.rip + BitVec.ofNat 64 (bytes C [.op (.bin .cmp .q (.reg r) (.reg r')), .jccA cc C.fault]) := by
  have e1 := stepP_cmp_rr hs hc
  set s1 := stepP p s with hs1
  have h1 : s1.stopped = false := by rw [e1]; exact hs
  have c1 : CodeAt C p s1.rip (.jccA cc C.fault :: rest) := by rw [e1]; exact codeAt_tail hc
  have e2 := stepP_jccA h1 c1 hF
  have f1 : s1.flags = Flags.sub .q (s.regs.get r) (s.regs.get r') s.flags := by rw [e1]
  have r1 : s1.rip = nxt C s.rip (.op (.bin .cmp .q (.reg r) (.reg r'))) := by rw [e1]
  have hrun : runP p 2 s = stepP p s1 := rfl
  rw [hrun, e2]
  refine ⟨h1, by rw [e1], by rw [e1], ?_⟩
  show (if Cc.eval cc s1.flags then C.fault else s1.rip + 6) = _
  rw [f1, r1]
  by_cases hb : Cc.eval cc (Flags.sub .q (s.regs.get r) (s.regs.get r') s.flags) = true
  · rw [if_pos hb, if_pos hb]
  · rw [if_neg hb, if_neg hb]
    simp only [nxt, bytes_cons, bytes_nil, AI.size, ofNat_add64, BitVec.add_assoc, Nat.add_zero]
    all_goals rfl

/-- **opSim_subNuw.** `ld rdx s0; ld rcx s1; cmp q rdx, rcx; jb FAULT; sub q rdx, rcx` computes `chk subNuw w` on zero-extended
    operands: FAULT at a borrow, else the difference (`rep_subnuw`). -/
theorem opSim_subNuw (C : Ctx3) (p : Program) (w : VIRL2.Width) (hF : canonical C.fault = true) :
    OpSim C p (.chk .subNuw w) := by
  intro xs cs u rest hd hcan hu hc hxs
  obtain ⟨x, y, rfl, rfl⟩ := decWL_bin hd
  simp only [List.map_cons, List.map_nil, encW, List.cons.injEq, and_true] at hcan
  obtain ⟨hcx, hcy⟩ := hcan
  have hx : rd u.mem (u.regs.get .r14 + slot 0) = x := by simpa using hxs 0 (by simp)
  have hy : rd u.mem (u.regs.get .r14 + slot 1) = y := by simpa using hxs 1 (by simp)
  have c0 : CodeAt C p u.rip (ld .rdx .r14 (slot 0) :: ld .rcx .r14 (slot 1) ::
      .op (.bin .cmp .q (.reg .rdx) (.reg .rcx)) :: .jccA .b C.fault :: .op (.bin .sub .q (.reg .rdx) (.reg .rcx)) :: rest) := by
    simpa [mopCode, chkCode, ldDC, binOp, List.append_assoc] using hc
  have e1 := stepP_ld hu c0
  set u1 := stepP p u
  have h1 : u1.stopped = false := by rw [e1]; exact hu
  have c1 : CodeAt C p u1.rip (ld .rcx .r14 (slot 1) ::
      .op (.bin .cmp .q (.reg .rdx) (.reg .rcx)) :: .jccA .b C.fault :: .op (.bin .sub .q (.reg .rdx) (.reg .rcx)) :: rest) := by
    rw [e1]; exact codeAt_tail c0
  have e2 := stepP_ld h1 c1
  set u2 := stepP p u1
  have h2 : u2.stopped = false := by rw [e2]; exact h1
  have c2 : CodeAt C p u2.rip (.op (.bin .cmp .q (.reg .rdx) (.reg .rcx)) :: .jccA .b C.fault ::
      .op (.bin .sub .q (.reg .rdx) (.reg .rcx)) :: rest) := by rw [e2]; exact codeAt_tail c1
  have rdx2 : u2.regs.get .rdx = x := by rw [e2, e1]; simp [hx]
  have rcx2 : u2.regs.get .rcx = y := by rw [e2]; simp [e1, hy]
  have mem2 : u2.mem = u.mem := by rw [e2, e1]
  have reg2 : ∀ r, r ≠ .rcx → r ≠ .rdx → u2.regs.get r = u.regs.get r := by
    intro r hc' hd'; rw [e2, e1]; simp [Regs.get_set_ne _ _ _ _ (Ne.symm hc'), Regs.get_set_ne _ _ _ _ (Ne.symm hd')]
  obtain ⟨g1, g2, g3, g4⟩ := rguard_run h2 hF c2
  have hrun : runP p 2 u = u2 := rfl
  set u4 := runP p 2 u2 with hu4
  rw [rdx2, rcx2, cc_b_sub, canon_toNat (width_le w) hcx, canon_toNat (width_le w) hcy] at g4
  have hxs' : x = rep (x.setWidth w.n) := hcx.symm
  have hys' : y = rep (y.setWidth w.n) := hcy.symm
  by_cases hb : (y.setWidth w.n).toNat ≤ (x.setWidth w.n).toNat
  · rw [if_neg (by simpa using hb)] at g4
    have c4 : CodeAt C p u4.rip (.op (.bin .sub .q (.reg .rdx) (.reg .rcx)) :: rest) := by
      rw [g4]; exact codeAt_right (a := [.op (.bin .cmp .q (.reg .rdx) (.reg .rcx)), .jccA .b C.fault]) c2
    have e5 := stepP_sub_rr g1 c4
    refine ⟨5, stepP p u4, rfl, by rw [e5]; exact g1, by rw [e5]; simp only; rw [g2, mem2], ?_, ?_⟩
    · intro r ha hc' hd'; rw [e5]; simp only [Regs.get_set_ne _ _ _ _ (Ne.symm hd')]; rw [g3]; exact reg2 r hc' hd'
    · simp only [apply_chk, VIRL2.Chk.ap, if_pos hb, Option.map_some]
      refine ⟨?_, ?_⟩
      · rw [e5]; simp only; rw [g4, e2, e1]
        simp only [mopCode, chkCode, ldDC, binOp, nxt, ld, bytes_append, bytes_cons, bytes_nil, AI.size, ofNat_add64,
          BitVec.add_assoc, Nat.add_zero]
      · rw [e5]; simp only [Regs.get_set_same]; rw [g3, rdx2, rcx2, hxs', hys', rep_subnuw (width_le w) _ _ hb]
        simp only [rep_setWidth (width_le w)]; rfl
  · rw [if_pos (by simpa using hb)] at g4
    refine ⟨2 + 2, u4, by rw [runP_add, hrun], g1, by rw [g2, mem2], ?_, ?_⟩
    · intro r ha hc' hd'; rw [g3]; exact reg2 r hc' hd'
    · simp only [apply_chk, VIRL2.Chk.ap, if_neg hb, Option.map_none]
      exact g4

/-- `shr q r, c` with a non-zero masked count (x86lean's `step_shift_reg_nonzero`). -/
theorem stepP_shr_imm {C : Ctx3} {p : Program} {s : Cpu} {r : GPR} {c : BitVec 8} {l : List AI}
    (hs : s.stopped = false) (hcnt : Flags.shiftCount .q c ≠ 0)
    (hc : CodeAt C p s.rip (.op (.shift .shr .q (.reg r) (.imm8 c)) :: l)) :
    ∃ f o, stepP p s = { s with regs := s.regs.set r (s.regs.get r >>> Flags.shiftCount .q c), flags := f, oracle := o, rip := nxt C s.rip (.op (.shift .shr .q (.reg r) (.imm8 c))) } := by
  rw [stepP_of_at hs (codeAt_head hc)]
  simp only [AI.toInstr]
  rw [step_shift_reg_nonzero .shr .q r c (live_of hs) hcnt]
  refine ⟨Flags.shiftFlags .shr .q (s.regs.get r) (s.regs.get r >>> Flags.shiftCount .q c) (Flags.shiftCount .q c)
    (s.oracle.bits s.oracle.cursor) (s.oracle.bits (s.oracle.cursor + 1)) (s.oracle.bits (s.oracle.cursor + 2)) s.flags,
    { s.oracle with cursor := s.oracle.cursor + 3 }, ?_⟩
  simp [Value.writeView, Cpu.getReg, nxt, AI.size]

/-- `nuwFit`'s count: the masked count of w is w mod 64. -/
theorem nuw_count (w : VIRL2.Width) : Flags.shiftCount .q (BitVec.ofNat 8 w.n) = w.n % 64 := by cases w <;> decide

/-- `.ne` after `test r, r`: the word is not zero. -/
theorem cc_ne_logic (x : W) (af : Bool) (f : Flags) : Cc.eval .ne (Flags.logic .q (x &&& x) af f) = !decide (x = 0) := by
  have := cc_e_logic x af f
  simp only [Cc.eval] at this ⊢
  rw [this]

/-- `.b` after `add`: x86lean's CF is the unsigned carry out of 64 bits. -/
theorem cc_b_add (x y : W) (f : Flags) : Cc.eval .b (Flags.add .q x y f) = decide (2 ^ 64 ≤ x.toNat + y.toNat) := by
  simp only [Cc.eval, Flags.add, Flags.addCF, Value.uval, Value.trunc_q, Size.bits]

/-- `mov q rax, rdx; shr q rax, c; test q rax, rax; jnz FAULT` with a count of w: at FAULT when rdx ≥ 2^w, else the next
    instruction; only rax among the registers changes. -/
theorem fitc_run {C : Ctx3} {p : Program} {s : Cpu} {w : VIRL2.Width} {c : BitVec 8} {rest : List AI}
    (hs : s.stopped = false) (hF : canonical C.fault = true)
    (hc : CodeAt C p s.rip (movr .rax .rdx :: .op (.shift .shr .q (.reg .rax) (.imm8 c)) ::
      .op (.bin .test .q (.reg .rax) (.reg .rax)) :: .jccA .ne C.fault :: rest))
    (hcount : Flags.shiftCount .q c = w.n) :
    (runP p 4 s).stopped = false ∧ (runP p 4 s).mem = s.mem ∧ (∀ r, r ≠ .rax → (runP p 4 s).regs.get r = s.regs.get r) ∧
      (runP p 4 s).rip = if (s.regs.get .rdx).toNat < 2 ^ w.n then
        s.rip + BitVec.ofNat 64 (bytes C [movr .rax .rdx, .op (.shift .shr .q (.reg .rax) (.imm8 c)),
          .op (.bin .test .q (.reg .rax) (.reg .rax)), .jccA .ne C.fault]) else C.fault := by
  have e1 := stepP_mov_rr (r := .rax) (r' := .rdx) hs hc
  set s1 := stepP p s with hs1
  have h1 : s1.stopped = false := by rw [e1]; exact hs
  have c1 : CodeAt C p s1.rip (.op (.shift .shr .q (.reg .rax) (.imm8 c)) ::
      .op (.bin .test .q (.reg .rax) (.reg .rax)) :: .jccA .ne C.fault :: rest) := by rw [e1]; exact codeAt_tail hc
  have hcnt : Flags.shiftCount .q c ≠ 0 := by rw [hcount]; exact Nat.pos_iff_ne_zero.mp (width_pos w)
  obtain ⟨f2, o2, e2⟩ := stepP_shr_imm h1 hcnt c1
  set s2 := stepP p s1 with hs2
  have h2 : s2.stopped = false := by rw [e2]; exact h1
  have c2 : CodeAt C p s2.rip (.op (.bin .test .q (.reg .rax) (.reg .rax)) :: .jccA .ne C.fault :: rest) := by
    rw [e2]; exact codeAt_tail c1
  obtain ⟨g1, g2, g3, g4⟩ := tguard_run h2 hF c2
  have rax2 : s2.regs.get .rax = s.regs.get .rdx >>> w.n := by rw [e2, e1]; simp [hcount]
  have hrun : runP p 4 s = runP p 2 s2 := rfl
  rw [hrun]
  refine ⟨g1, by rw [g2, e2, e1], fun r hr => by rw [g3, e2, e1]; simp [Regs.get_set_ne _ _ _ _ (Ne.symm hr)], ?_⟩
  rw [g4, cc_ne_logic, rax2]
  by_cases hb : (s.regs.get .rdx).toNat < 2 ^ w.n
  · have h0 : s.regs.get .rdx >>> w.n = 0 := (nuw_fit_iff _ _).mpr hb
    rw [if_neg (by simpa using h0), if_pos hb, e2, e1]
    simp only [nxt, movr, bytes_cons, bytes_nil, AI.size, ofNat_add64, BitVec.add_assoc, Nat.add_zero]
  · have h0 : ¬ (s.regs.get .rdx >>> w.n = 0) := fun h => hb ((nuw_fit_iff _ _).mp h)
    rw [if_pos (by simpa using h0), if_neg hb]

/-- **nuwFit_run.** `nuwFit C w` at w < 64: at FAULT when rdx ≥ 2^w, else the next instruction; only rax changes. The count is
    read through `nuw_count`. -/
theorem nuwFit_run {C : Ctx3} {p : Program} {s : Cpu} {w : VIRL2.Width} {rest : List AI} (hs : s.stopped = false)
    (hF : canonical C.fault = true) (hw : w.n < 64) (hc : CodeAt C p s.rip (nuwFit C w ++ rest)) :
    (runP p 4 s).stopped = false ∧ (runP p 4 s).mem = s.mem ∧ (∀ r, r ≠ .rax → (runP p 4 s).regs.get r = s.regs.get r) ∧
      (runP p 4 s).rip = if (s.regs.get .rdx).toNat < 2 ^ w.n then s.rip + BitVec.ofNat 64 (bytes C (nuwFit C w))
        else C.fault := by
  have hc' := hc
  simp only [nuwFit, List.cons_append, List.nil_append] at hc'
  obtain ⟨g1, g2, g3, g4⟩ := fitc_run (w := w) hs hF hc' (by rw [nuw_count, Nat.mod_eq_of_lt hw])
  exact ⟨g1, g2, g3, by rw [g4]; rfl⟩

theorem width_lt64 (w : VIRL2.Width) (hw : w.n < 64) : w.n ≤ 32 := by revert hw; cases w <;> decide

theorem width_eq64 (w : VIRL2.Width) (hw : ¬ w.n < 64) : w.n = 64 := by have := width_le w; omega

/-- **opSim_addNuw.** At w < 64: `ld rdx s0; ld rcx s1; add q rdx, rcx; nuwFit`; at w = 64: `…; add q rdx, rcx; jb FAULT`.
    Each computes `chk addNuw w` on zero-extended operands (`rep_add_nowrap`). -/
theorem opSim_addNuw (C : Ctx3) (p : Program) (w : VIRL2.Width) (hF : canonical C.fault = true) :
    OpSim C p (.chk .addNuw w) := by
  intro xs cs u rest hd hcan hu hc hxs
  obtain ⟨x, y, rfl, rfl⟩ := decWL_bin hd
  simp only [List.map_cons, List.map_nil, encW, List.cons.injEq, and_true] at hcan
  obtain ⟨hcx, hcy⟩ := hcan
  have hx : rd u.mem (u.regs.get .r14 + slot 0) = x := by simpa using hxs 0 (by simp)
  have hy : rd u.mem (u.regs.get .r14 + slot 1) = y := by simpa using hxs 1 (by simp)
  have hxs' : x = rep (x.setWidth w.n) := hcx.symm
  have hys' : y = rep (y.setWidth w.n) := hcy.symm
  have hxN := canon_toNat (width_le w) hcx
  have hyN := canon_toNat (width_le w) hcy
  -- the common prefix: ld rdx s0; ld rcx s1; add q rdx, rcx
  have pre : ∀ tl : List AI, CodeAt C p u.rip (ld .rdx .r14 (slot 0) :: ld .rcx .r14 (slot 1) ::
      .op (.bin .add .q (.reg .rdx) (.reg .rcx)) :: tl) →
      CodeAt C p (runP p 3 u).rip tl ∧ (runP p 3 u).stopped = false ∧ (runP p 3 u).mem = u.mem ∧
      (runP p 3 u).regs.get .rdx = x + y ∧
      (runP p 3 u).flags = Flags.add .q x y (runP p 2 u).flags ∧
      (∀ r, r ≠ .rcx → r ≠ .rdx → (runP p 3 u).regs.get r = u.regs.get r) ∧
      (runP p 3 u).rip = u.rip + BitVec.ofNat 64 (bytes C [ld .rdx .r14 (slot 0), ld .rcx .r14 (slot 1),
        .op (.bin .add .q (.reg .rdx) (.reg .rcx))]) := by
    intro tl c0
    have e1 := stepP_ld hu c0
    have h1 : (stepP p u).stopped = false := by rw [e1]; exact hu
    have c1 : CodeAt C p (stepP p u).rip (ld .rcx .r14 (slot 1) :: .op (.bin .add .q (.reg .rdx) (.reg .rcx)) :: tl) := by
      rw [e1]; exact codeAt_tail c0
    have e2 := stepP_ld h1 c1
    have h2 : (stepP p (stepP p u)).stopped = false := by rw [e2]; exact h1
    have c2 : CodeAt C p (stepP p (stepP p u)).rip (.op (.bin .add .q (.reg .rdx) (.reg .rcx)) :: tl) := by
      rw [e2]; exact codeAt_tail c1
    have e3 := stepP_add_rr h2 c2
    have r2 : (stepP p (stepP p u)).regs.get .rdx = x ∧ (stepP p (stepP p u)).regs.get .rcx = y := by
      rw [e2, e1]; simp [hx, hy]
    have hr3 : runP p 3 u = stepP p (stepP p (stepP p u)) := rfl
    have hr2 : runP p 2 u = stepP p (stepP p u) := rfl
    rw [hr3, hr2]
    refine ⟨by rw [e3]; exact codeAt_tail c2, by rw [e3]; exact h2, by rw [e3, e2, e1], ?_, by rw [e3, r2.1, r2.2],
      ?_, ?_⟩
    · rw [e3]; simp only [Regs.get_set_same]; rw [r2.1, r2.2]
    · intro r hc' hd'; rw [e3, e2, e1]
      simp [Regs.get_set_ne _ _ _ _ (Ne.symm hc'), Regs.get_set_ne _ _ _ _ (Ne.symm hd')]
    · rw [e3, e2, e1]
      simp only [nxt, ld, bytes_cons, bytes_nil, AI.size, ofNat_add64, BitVec.add_assoc, Nat.add_zero]
  by_cases hw : w.n < 64
  · have c0 : CodeAt C p u.rip (ld .rdx .r14 (slot 0) :: ld .rcx .r14 (slot 1) ::
        .op (.bin .add .q (.reg .rdx) (.reg .rcx)) :: (nuwFit C w ++ rest)) := by
      simpa [mopCode, chkCode, hw, ldDC, binOp, List.append_assoc] using hc
    obtain ⟨c3, s3, m3, rdx3, _, reg3, rip3⟩ := pre _ c0
    obtain ⟨g1, g2, g3, g4⟩ := nuwFit_run s3 hF hw c3
    have h32 := width_lt64 w hw
    have hsum : (x + y).toNat = (x.setWidth w.n).toNat + (y.setWidth w.n).toNat := by
      have ha := (x.setWidth w.n).isLt; have hb := (y.setWidth w.n).isLt
      have hp : 2 ^ w.n ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) h32
      have h3264 : (2:Nat) ^ 32 * 2 ≤ 2 ^ 64 := by decide
      rw [BitVec.toNat_add_of_lt (by rw [hxN, hyN]; omega), hxN, hyN]
    rw [rdx3, hsum] at g4
    by_cases hb : (x.setWidth w.n).toNat + (y.setWidth w.n).toNat < 2 ^ w.n
    · rw [if_pos hb] at g4
      refine ⟨3 + 4, runP p 4 (runP p 3 u), by rw [runP_add], g1, by rw [g2, m3], ?_, ?_⟩
      · intro r ha hc' hd'; rw [g3 r ha]; exact reg3 r hc' hd'
      · simp only [apply_chk, VIRL2.Chk.ap, if_pos hb, Option.map_some]
        refine ⟨?_, ?_⟩
        · rw [g4, rip3]
          simp only [mopCode, chkCode, hw, if_true, ldDC, binOp, ld, bytes_append, bytes_cons, bytes_nil, ofNat_add64,
            BitVec.add_assoc, Nat.add_zero]
        · rw [g3 .rdx (by decide), rdx3, hxs', hys', rep_add_nowrap (width_le w) _ _ (by
            simpa only [rep_setWidth (width_le w)] using hb)]
          simp only [rep_setWidth (width_le w)]; rfl
    · rw [if_neg hb] at g4
      refine ⟨3 + 4, runP p 4 (runP p 3 u), by rw [runP_add], g1, by rw [g2, m3], ?_, ?_⟩
      · intro r ha hc' hd'; rw [g3 r ha]; exact reg3 r hc' hd'
      · simp only [apply_chk, VIRL2.Chk.ap, if_neg hb, Option.map_none]
        exact g4
  · have h64 := width_eq64 w hw
    have c0 : CodeAt C p u.rip (ld .rdx .r14 (slot 0) :: ld .rcx .r14 (slot 1) ::
        .op (.bin .add .q (.reg .rdx) (.reg .rcx)) :: .jccA .b C.fault :: rest) := by
      simpa [mopCode, chkCode, hw, ldDC, binOp, List.append_assoc] using hc
    obtain ⟨c3, s3, m3, rdx3, fl3, reg3, rip3⟩ := pre _ c0
    have e4 := stepP_jccA s3 c3 hF
    rw [fl3, cc_b_add, hxN, hyN] at e4
    have hpow : (2 : Nat) ^ 64 = 2 ^ w.n := by rw [h64]
    by_cases hb : (x.setWidth w.n).toNat + (y.setWidth w.n).toNat < 2 ^ w.n
    · have hnb : ¬ (2 ^ 64 ≤ (x.setWidth w.n).toNat + (y.setWidth w.n).toNat) := by rw [hpow]; omega
      refine ⟨3 + 1, stepP p (runP p 3 u), by rw [runP_add]; rfl, by rw [e4]; exact s3, by rw [e4]; exact m3, ?_, ?_⟩
      · intro r ha hc' hd'; rw [e4]; exact reg3 r hc' hd'
      · simp only [apply_chk, VIRL2.Chk.ap, if_pos hb, Option.map_some]
        refine ⟨?_, ?_⟩
        · rw [e4]; simp only [hnb, if_false, decide_false, Bool.false_eq_true]; rw [rip3]
          simp only [mopCode, chkCode, hw, if_false, ldDC, binOp, ld, bytes_append, bytes_cons, bytes_nil, AI.size,
            ofNat_add64, BitVec.add_assoc, Nat.add_zero]
          all_goals rfl
        · rw [e4]; simp only; rw [rdx3, hxs', hys', rep_add_nowrap (width_le w) _ _ (by
            simpa only [rep_setWidth (width_le w)] using hb)]
          simp only [rep_setWidth (width_le w)]; rfl
    · have hnb : 2 ^ 64 ≤ (x.setWidth w.n).toNat + (y.setWidth w.n).toNat := by rw [hpow]; omega
      refine ⟨3 + 1, stepP p (runP p 3 u), by rw [runP_add]; rfl, by rw [e4]; exact s3, by rw [e4]; exact m3, ?_, ?_⟩
      · intro r ha hc' hd'; rw [e4]; exact reg3 r hc' hd'
      · simp only [apply_chk, VIRL2.Chk.ap, if_neg hb, Option.map_none]
        rw [e4]
        show (if _ then C.fault else _) = C.fault
        rw [decide_eq_true hnb]; rfl

/-! ## `mulNuw` (Addendum 28) -/

/-- **stepP_mul_q.** `mul q rcx`: rax := the low half of rax · rcx, rdx := the high half, OF := (high half ≠ 0); memory untouched.
    x86lean has no success equation for the one-operand `mul`; this is `step` unfolded. -/
theorem stepP_mul_q {C : Ctx3} {p : Program} {s : Cpu} {l : List AI} (hs : s.stopped = false)
    (hc : CodeAt C p s.rip (.op (.muldiv .mul .q (.reg .rcx)) :: l)) :
    (stepP p s).stopped = false ∧ (stepP p s).rip = nxt C s.rip (.op (.muldiv .mul .q (.reg .rcx))) ∧
      (stepP p s).mem = s.mem ∧
      (stepP p s).regs = (s.regs.set .rax (BitVec.ofNat 64 ((s.regs.get .rax).toNat * (s.regs.get .rcx).toNat % 2 ^ 64))).set
        .rdx (BitVec.ofNat 64 ((s.regs.get .rax).toNat * (s.regs.get .rcx).toNat / 2 ^ 64)) ∧
      Cc.eval .o (stepP p s).flags =
        (BitVec.ofNat 64 ((s.regs.get .rax).toNat * (s.regs.get .rcx).toNat / 2 ^ 64) != 0) := by
  have hL := live_of hs
  rw [stepP_of_at hs (codeAt_head hc)]
  simp only [AI.toInstr]
  simp [step, hL, Cpu.getReg, Cpu.readOperand, Cpu.undefBit, Oracle.draw, Cpu.setFlags, Cpu.setMdPair, Cpu.setReg,
    Cpu.setRip, Value.writeView, nxt, AI.size, Cpu.stopped, Value.mulPair, Value.mulOverflow, Value.uval, Size.bits,
    Flags.mulFlags, Cc.eval]

/-- The high half's word is 0 exactly when the product is below 2^64. -/
theorem mul_hi_zero (x y : W) : BitVec.ofNat 64 (x.toNat * y.toNat / 2 ^ 64) = 0 ↔ x.toNat * y.toNat < 2 ^ 64 := by
  have hp : x.toNat * y.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' x.isLt y.isLt
  have hq : x.toNat * y.toNat / 2 ^ 64 < 2 ^ 64 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 64)).mpr hp
  constructor
  · intro h
    have h0 := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq] at h0
    exact Nat.lt_of_not_le (fun hc => by have := Nat.div_pos hc (Nat.two_pow_pos 64); simp at h0; omega)
  · intro h; rw [Nat.div_eq_of_lt h]; rfl

/-- The low half's word is the word product. -/
theorem mul_lo (x y : W) : BitVec.ofNat 64 (x.toNat * y.toNat % 2 ^ 64) = x * y := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul]

/-- **opSim_mulNuw.** At w < 64: `ld rdx s0; ld rcx s1; imul q rdx, rcx; nuwFit`; at w = 64: `ld rax s0; ld rcx s1; mul q rcx;
    jo FAULT; mov q rdx, rax`. Each computes `chk mulNuw w` on zero-extended operands (`rep_mul_nowrap`). -/
theorem opSim_mulNuw (C : Ctx3) (p : Program) (w : VIRL2.Width) (hF : canonical C.fault = true) :
    OpSim C p (.chk .mulNuw w) := by
  intro xs cs u rest hd hcan hu hc hxs
  obtain ⟨x, y, rfl, rfl⟩ := decWL_bin hd
  simp only [List.map_cons, List.map_nil, encW, List.cons.injEq, and_true] at hcan
  obtain ⟨hcx, hcy⟩ := hcan
  have hx : rd u.mem (u.regs.get .r14 + slot 0) = x := by simpa using hxs 0 (by simp)
  have hy : rd u.mem (u.regs.get .r14 + slot 1) = y := by simpa using hxs 1 (by simp)
  have hxs' : x = rep (x.setWidth w.n) := hcx.symm
  have hys' : y = rep (y.setWidth w.n) := hcy.symm
  have hxN := canon_toNat (width_le w) hcx
  have hyN := canon_toNat (width_le w) hcy
  by_cases hw : w.n < 64
  · have c0 : CodeAt C p u.rip (ld .rdx .r14 (slot 0) :: ld .rcx .r14 (slot 1) ::
        .op (.imulr .q .rdx (.reg .rcx) none) :: (nuwFit C w ++ rest)) := by
      simpa [mopCode, chkCode, hw, ldDC, binOp, List.append_assoc] using hc
    have e1 := stepP_ld hu c0
    set u1 := stepP p u
    have h1 : u1.stopped = false := by rw [e1]; exact hu
    have c1 : CodeAt C p u1.rip (ld .rcx .r14 (slot 1) :: .op (.imulr .q .rdx (.reg .rcx) none) :: (nuwFit C w ++ rest)) := by
      rw [e1]; exact codeAt_tail c0
    have e2 := stepP_ld h1 c1
    set u2 := stepP p u1
    have h2 : u2.stopped = false := by rw [e2]; exact h1
    have c2 : CodeAt C p u2.rip (.op (.imulr .q .rdx (.reg .rcx) none) :: (nuwFit C w ++ rest)) := by
      rw [e2]; exact codeAt_tail c1
    have rdx2 : u2.regs.get .rdx = x := by rw [e2, e1]; simp [hx]
    have rcx2 : u2.regs.get .rcx = y := by rw [e2]; simp [e1, hy]
    have e3 := stepP_imul_rr h2 c2
    set u3 := stepP p u2
    have h3 : u3.stopped = false := by rw [e3]; exact h2
    have c3 : CodeAt C p u3.rip (nuwFit C w ++ rest) := by rw [e3]; exact codeAt_tail c2
    have rdx3 : u3.regs.get .rdx = x * y := by rw [e3]; simp only [Regs.get_set_same]; rw [rdx2, rcx2]
    obtain ⟨g1, g2, g3, g4⟩ := nuwFit_run h3 hF hw c3
    have h32 := width_lt64 w hw
    have hprod : (x * y).toNat = (x.setWidth w.n).toNat * (y.setWidth w.n).toNat := by
      have ha := (x.setWidth w.n).isLt; have hb := (y.setWidth w.n).isLt
      have hp : 2 ^ w.n ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) h32
      have hm : (x.setWidth w.n).toNat * (y.setWidth w.n).toNat < 2 ^ 32 * 2 ^ 32 :=
        Nat.mul_lt_mul'' (Nat.lt_of_lt_of_le ha hp) (Nat.lt_of_lt_of_le hb hp)
      have hk : (2 : Nat) ^ 32 * 2 ^ 32 = 2 ^ 64 := by decide
      rw [BitVec.toNat_mul_of_lt (by rw [hxN, hyN, ← hk]; exact hm), hxN, hyN]
    rw [rdx3, hprod] at g4
    have reg3 : ∀ r, r ≠ .rcx → r ≠ .rdx → u3.regs.get r = u.regs.get r := by
      intro r hc' hd'; rw [e3, e2, e1]
      simp [Regs.get_set_ne _ _ _ _ (Ne.symm hc'), Regs.get_set_ne _ _ _ _ (Ne.symm hd')]
    have hrun3 : runP p 3 u = u3 := rfl
    by_cases hb : (x.setWidth w.n).toNat * (y.setWidth w.n).toNat < 2 ^ w.n
    · rw [if_pos hb] at g4
      refine ⟨3 + 4, runP p 4 u3, by rw [runP_add, hrun3], g1, by rw [g2, e3, e2, e1], ?_, ?_⟩
      · intro r ha hc' hd'; rw [g3 r ha]; exact reg3 r hc' hd'
      · simp only [apply_chk, VIRL2.Chk.ap, if_pos hb, Option.map_some]
        refine ⟨?_, ?_⟩
        · rw [g4, e3, e2, e1]
          simp only [mopCode, chkCode, hw, if_true, ldDC, binOp, nxt, ld, bytes_append, bytes_cons, bytes_nil, AI.size,
            ofNat_add64, BitVec.add_assoc, Nat.add_zero]
        · rw [g3 .rdx (by decide), rdx3, hxs', hys', rep_mul_nowrap (width_le w) _ _ (by
            simpa only [rep_setWidth (width_le w)] using hb)]
          simp only [rep_setWidth (width_le w)]; rfl
    · rw [if_neg hb] at g4
      refine ⟨3 + 4, runP p 4 u3, by rw [runP_add, hrun3], g1, by rw [g2, e3, e2, e1], ?_, ?_⟩
      · intro r ha hc' hd'; rw [g3 r ha]; exact reg3 r hc' hd'
      · simp only [apply_chk, VIRL2.Chk.ap, if_neg hb, Option.map_none]
        exact g4
  · have h64 := width_eq64 w hw
    have c0 : CodeAt C p u.rip (ld .rax .r14 (slot 0) :: ld .rcx .r14 (slot 1) ::
        .op (.muldiv .mul .q (.reg .rcx)) :: .jccA .o C.fault :: movr .rdx .rax :: rest) := by
      simpa [mopCode, chkCode, hw, ldAC, List.append_assoc] using hc
    have e1 := stepP_ld hu c0
    set u1 := stepP p u
    have h1 : u1.stopped = false := by rw [e1]; exact hu
    have c1 : CodeAt C p u1.rip (ld .rcx .r14 (slot 1) :: .op (.muldiv .mul .q (.reg .rcx)) :: .jccA .o C.fault ::
        movr .rdx .rax :: rest) := by rw [e1]; exact codeAt_tail c0
    have e2 := stepP_ld h1 c1
    set u2 := stepP p u1
    have h2 : u2.stopped = false := by rw [e2]; exact h1
    have c2 : CodeAt C p u2.rip (.op (.muldiv .mul .q (.reg .rcx)) :: .jccA .o C.fault :: movr .rdx .rax :: rest) := by
      rw [e2]; exact codeAt_tail c1
    have rax2 : u2.regs.get .rax = x := by rw [e2, e1]; simp [hx]
    have rcx2 : u2.regs.get .rcx = y := by rw [e2]; simp [e1, hy]
    obtain ⟨s3, rip3, m3, r3, o3⟩ := stepP_mul_q h2 c2
    set u3 := stepP p u2 with hu3
    have c3 : CodeAt C p u3.rip (.jccA .o C.fault :: movr .rdx .rax :: rest) := by rw [rip3]; exact codeAt_tail c2
    have e4 := stepP_jccA s3 c3 hF
    set u4 := stepP p u3 with hu4
    rw [rax2, rcx2] at o3 r3
    have reg3 : ∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .rdx → u3.regs.get r = u.regs.get r := by
      intro r ha hc' hd'; rw [r3, Regs.get_set_ne _ _ _ _ (Ne.symm hd'), Regs.get_set_ne _ _ _ _ (Ne.symm ha), e2, e1]
      simp [Regs.get_set_ne _ _ _ _ (Ne.symm hc'), Regs.get_set_ne _ _ _ _ (Ne.symm ha)]
    have hpow : (2 : Nat) ^ 64 = 2 ^ w.n := by rw [h64]
    by_cases hb : (x.setWidth w.n).toNat * (y.setWidth w.n).toNat < 2 ^ w.n
    · have hlt : x.toNat * y.toNat < 2 ^ 64 := by rw [hxN, hyN, hpow]; exact hb
      have ho : Cc.eval .o u3.flags = false := by rw [o3, (mul_hi_zero x y).mpr hlt]; rfl
      have rip4 : u4.rip = u3.rip + BitVec.ofNat 64 (AI.size C (.jccA .o C.fault)) := by
        rw [e4, ho]; simp only [Bool.false_eq_true, if_false, AI.size]; rfl
      have h4 : u4.stopped = false := by rw [e4]; exact s3
      have c4 : CodeAt C p u4.rip (movr .rdx .rax :: rest) := by rw [rip4]; exact codeAt_tail c3
      have e5 := stepP_mov_rr (s := u4) (r := .rdx) (r' := .rax) (l := rest) h4 c4
      refine ⟨5, stepP p u4, rfl, by rw [e5]; exact h4, by rw [e5, e4, m3, e2, e1], ?_, ?_⟩
      · intro r ha hc' hd'; rw [e5]; simp only [Regs.get_set_ne _ _ _ _ (Ne.symm hd')]; rw [e4]; exact reg3 r ha hc' hd'
      · simp only [apply_chk, VIRL2.Chk.ap, if_pos hb, Option.map_some]
        refine ⟨?_, ?_⟩
        · rw [e5]; simp only; rw [rip4, rip3, e2, e1]
          simp only [mopCode, chkCode, hw, if_false, ldAC, movr, nxt, ld, bytes_append, bytes_cons, bytes_nil, AI.size,
            ofNat_add64, BitVec.add_assoc, Nat.add_zero]
        · rw [e5]; simp only [Regs.get_set_same]; rw [e4]; simp only; rw [r3]
          simp only [Regs.get_set_ne _ _ _ _ (show GPR.rdx ≠ GPR.rax by decide), Regs.get_set_same]
          rw [mul_lo, hxs', hys', rep_mul_nowrap (width_le w) _ _ (by simpa only [rep_setWidth (width_le w)] using hb)]
          simp only [rep_setWidth (width_le w)]; rfl
    · have hge : ¬ (x.toNat * y.toNat < 2 ^ 64) := by rw [hxN, hyN, hpow]; exact hb
      have ho : Cc.eval .o u3.flags = true := by
        rw [o3]; simpa using (fun h => hge ((mul_hi_zero x y).mp h))
      refine ⟨4, u4, rfl, by rw [e4]; exact s3, by rw [e4, m3, e2, e1], ?_, ?_⟩
      · intro r ha hc' hd'; rw [e4]; exact reg3 r ha hc' hd'
      · simp only [apply_chk, VIRL2.Chk.ap, if_neg hb, Option.map_none]
        rw [e4, ho]; rfl

/-! ## `addNsw`, `subNsw`, `mulNsw` (Addendum 29) -/

/-- §3's 64-bit fit is the S1 range check. -/
theorem fitsS64 (z : Int) : VIRL2.fitsS 64 z = inRange z := rfl

theorem ovf_add (x y : W) : BitVec.saddOverflow x y = !VIRL2.fitsS 64 (x.toInt + y.toInt) := by
  rw [fitsS64, inRange_iff, Bool.not_not]; rfl

theorem ovf_sub (x y : W) : BitVec.ssubOverflow x y = !VIRL2.fitsS 64 (x.toInt - y.toInt) := by
  rw [fitsS64, inRange_iff, Bool.not_not]; rfl

theorem ovf_mul (x y : W) : BitVec.smulOverflow x y = !VIRL2.fitsS 64 (x.toInt * y.toInt) := by
  rw [fitsS64, inRange_iff, Bool.not_not]; rfl

/-- **stepP_nsw.** `add`, `sub` or `imul q rdx, rcx`: rdx := `binW o`, memory untouched, and OF is §3's 64-bit misfit of the exact
    integer operation. -/
theorem stepP_nsw {C : Ctx3} {p : Program} {s : Cpu} {o : VIRL2.Bin} {l : List AI} (ho : nswOp o = true)
    (hs : s.stopped = false) (hc : CodeAt C p s.rip (.op (binOp o) :: l)) :
    (stepP p s).stopped = false ∧ (stepP p s).rip = nxt C s.rip (.op (binOp o)) ∧ (stepP p s).mem = s.mem ∧
      (stepP p s).regs = s.regs.set .rdx (binW o (s.regs.get .rdx) (s.regs.get .rcx)) ∧
      Cc.eval .o (stepP p s).flags = !VIRL2.fitsS 64 (nswZ o (s.regs.get .rdx).toInt (s.regs.get .rcx).toInt) := by
  cases o
  · rw [stepP_add_rr hs hc]
    exact ⟨hs, rfl, rfl, rfl, by simp only [eval_o_add]; exact ovf_add _ _⟩
  · rw [stepP_sub_rr hs hc]
    exact ⟨hs, rfl, rfl, rfl, by simp only [eval_o_sub]; exact ovf_sub _ _⟩
  · rw [stepP_imul_rr hs hc]
    exact ⟨hs, rfl, rfl, rfl, by simp only [Cc.eval, Flags.mulFlags]; exact ovf_mul _ _⟩
  all_goals simp [nswOp] at ho

/-- **opSim_nsw.** `nswCode C o w` meets the contract of `chk c w` when `c.ap` is §3's checked o: FAULT unless the exact integer
    `nswZ o` of the signed readings fits w, else `o.ap`. On ANY operand words: no invariant. -/
theorem opSim_nsw {C : Ctx3} {p : Program} {c : VIRL2.Chk} {o : VIRL2.Bin} {w : VIRL2.Width} (hF : canonical C.fault = true)
    (hcode : mopCode C (.chk c w) = nswCode C o w) (ho : nswOp o = true)
    (hap : ∀ a b : BitVec w.n, c.ap a b = if VIRL2.fitsS w.n (nswZ o a.toInt b.toInt) then some (o.ap a b) else none) :
    OpSim C p (.chk c w) := by
  intro xs cs u rest hd _ hu hc hxs
  obtain ⟨x, y, rfl, rfl⟩ := decWL_bin hd
  have hx : rd u.mem (u.regs.get .r14 + slot 0) = x := by simpa using hxs 0 (by simp)
  have hy : rd u.mem (u.regs.get .r14 + slot 1) = y := by simpa using hxs 1 (by simp)
  rw [hcode] at hc
  -- the two loads, for either tail
  have pre : ∀ tl : List AI, CodeAt C p u.rip (ld .rdx .r14 (slot 0) :: ld .rcx .r14 (slot 1) :: tl) →
      CodeAt C p (runP p 2 u).rip tl ∧ (runP p 2 u).stopped = false ∧ (runP p 2 u).mem = u.mem ∧
      (runP p 2 u).regs.get .rdx = x ∧ (runP p 2 u).regs.get .rcx = y ∧
      (∀ r, r ≠ .rcx → r ≠ .rdx → (runP p 2 u).regs.get r = u.regs.get r) ∧
      (runP p 2 u).rip = u.rip + BitVec.ofNat 64 (bytes C [ld .rdx .r14 (slot 0), ld .rcx .r14 (slot 1)]) := by
    intro tl c0
    have e1 := stepP_ld hu c0
    have h1 : (stepP p u).stopped = false := by rw [e1]; exact hu
    have c1 : CodeAt C p (stepP p u).rip (ld .rcx .r14 (slot 1) :: tl) := by rw [e1]; exact codeAt_tail c0
    have e2 := stepP_ld h1 c1
    have r2 : (stepP p (stepP p u)).regs.get .rdx = x ∧ (stepP p (stepP p u)).regs.get .rcx = y := by
      rw [e2, e1]; simp [hx, hy]
    have hr2 : runP p 2 u = stepP p (stepP p u) := rfl
    rw [hr2]
    refine ⟨by rw [e2]; exact codeAt_tail c1, by rw [e2]; exact h1, by rw [e2, e1], r2.1, r2.2, ?_, ?_⟩
    · intro r hc' hd'; rw [e2, e1]
      simp [Regs.get_set_ne _ _ _ _ (Ne.symm hc'), Regs.get_set_ne _ _ _ _ (Ne.symm hd')]
    · rw [e2, e1]
      simp only [nxt, ld, bytes_cons, bytes_nil, AI.size, ofNat_add64, BitVec.add_assoc, Nat.add_zero]
  have hn := width_le w
  have hp := width_pos w
  by_cases hw : w.n < 64
  · have h32 := width_lt64 w hw
    have c0 : CodeAt C p u.rip (ld .rdx .r14 (slot 0) :: ld .rcx .r14 (slot 1) :: (sx w .rdx ++ (sx w .rcx ++
        (.op (binOp o) :: movr .rax .rdx :: (sx w .rax ++ (.op (.bin .cmp .q (.reg .rax) (.reg .rdx)) ::
          .jccA .ne C.fault :: (zx w ++ rest))))))) := by
      simpa [nswCode, hw, ldDC, List.append_assoc] using hc
    obtain ⟨c2, s2, m2, rdx2, rcx2, reg2, rip2⟩ := pre _ c0
    -- sx w rdx; sx w rcx
    obtain ⟨n3, u3, hr3, s3, rip3, m3, rdx3, reg3⟩ := sx_run s2 c2
    have c3 : CodeAt C p u3.rip (sx w .rcx ++ (.op (binOp o) :: movr .rax .rdx :: (sx w .rax ++
        (.op (.bin .cmp .q (.reg .rax) (.reg .rdx)) :: .jccA .ne C.fault :: (zx w ++ rest))))) := by
      rw [rip3]; exact codeAt_right c2
    obtain ⟨n4, u4, hr4, s4, rip4, m4, rcx4, reg4⟩ := sx_run s3 c3
    have c4 : CodeAt C p u4.rip (.op (binOp o) :: movr .rax .rdx :: (sx w .rax ++
        (.op (.bin .cmp .q (.reg .rax) (.reg .rdx)) :: .jccA .ne C.fault :: (zx w ++ rest)))) := by
      rw [rip4]; exact codeAt_right c3
    have rdx4 : u4.regs.get .rdx = sxW w.n x := by rw [reg4 .rdx (by decide), rdx3, rdx2]
    have rcx4' : u4.regs.get .rcx = sxW w.n y := by rw [rcx4, reg3 .rcx (by decide), rcx2]
    -- OP q rdx, rcx
    obtain ⟨s5, rip5, m5, regs5, _⟩ := stepP_nsw ho s4 c4
    set u5 := stepP p u4 with hu5
    obtain ⟨r, hr⟩ : ∃ r, r = binW o (sxW w.n x) (sxW w.n y) := ⟨_, rfl⟩
    have rdx5 : u5.regs.get .rdx = r := by rw [regs5, Regs.get_set_same, rdx4, rcx4', hr]
    have c5 : CodeAt C p u5.rip (movr .rax .rdx :: (sx w .rax ++
        (.op (.bin .cmp .q (.reg .rax) (.reg .rdx)) :: .jccA .ne C.fault :: (zx w ++ rest)))) := by
      rw [rip5]; exact codeAt_tail c4
    -- mov q rax, rdx
    have e6 := stepP_mov_rr (r := .rax) (r' := .rdx) s5 c5
    set u6 := stepP p u5 with hu6
    have s6 : u6.stopped = false := by rw [e6]; exact s5
    have c6 : CodeAt C p u6.rip (sx w .rax ++ (.op (.bin .cmp .q (.reg .rax) (.reg .rdx)) :: .jccA .ne C.fault ::
        (zx w ++ rest))) := by rw [e6]; exact codeAt_tail c5
    have rax6 : u6.regs.get .rax = r := by rw [e6]; simp [rdx5]
    have rdx6 : u6.regs.get .rdx = r := by rw [e6]; simp [rdx5]
    have reg6 : ∀ r', r' ≠ .rax → u6.regs.get r' = u5.regs.get r' := by
      intro r' h; rw [e6]; simp [Regs.get_set_ne _ _ _ _ (Ne.symm h)]
    have m6 : u6.mem = u5.mem := by rw [e6]
    -- sx w rax
    obtain ⟨n7, u7, hr7, s7, rip7, m7, rax7, reg7⟩ := sx_run s6 c6
    have c7 : CodeAt C p u7.rip (.op (.bin .cmp .q (.reg .rax) (.reg .rdx)) :: .jccA .ne C.fault :: (zx w ++ rest)) := by
      rw [rip7]; exact codeAt_right c6
    have rdx7 : u7.regs.get .rdx = r := by rw [reg7 .rdx (by decide), rdx6]
    -- cmp q rax, rdx; jne FAULT
    obtain ⟨g1, g2, g3, g4⟩ := rguard_run s7 hF c7
    set u9 := runP p 2 u7 with hu9
    rw [rax7, rax6, rdx7, cc_ne_sub] at g4
    have hex : r.toInt = nswZ o (x.setWidth w.n).toInt (y.setWidth w.n).toInt := by
      rw [hr]; exact nsw_exact h32 ho _ _ (sx_toInt hn hp x) (sx_toInt hn hp y)
    have hfit : sxW w.n r = r ↔ VIRL2.fitsS w.n (nswZ o (x.setWidth w.n).toInt (y.setWidth w.n).toInt) = true := by
      rw [← hex]; exact sx_fit hn hp r
    by_cases hb : VIRL2.fitsS w.n (nswZ o (x.setWidth w.n).toInt (y.setWidth w.n).toInt) = true
    · have he : sxW w.n r = r := hfit.mpr hb
      rw [if_neg (by simp [he])] at g4
      have c9 : CodeAt C p u9.rip (zx w ++ rest) := by
        rw [g4]; exact codeAt_right (a := [.op (.bin .cmp .q (.reg .rax) (.reg .rdx)), .jccA .ne C.fault]) c7
      obtain ⟨n10, u10, hr10, s10, rip10, m10, rdx10, reg10⟩ := zx_run g1 c9
      refine ⟨2 + n3 + n4 + 1 + 1 + n7 + 2 + n10, u10, ?_, s10, ?_, ?_, ?_⟩
      · rw [runP_add, runP_add, runP_add, runP_add, runP_add, runP_add, runP_add, hr3, hr4,
          show runP p 1 u4 = u5 from rfl, show runP p 1 u5 = u6 from rfl, hr7, ← hu9, hr10]
      · rw [m10, g2, m7, m6, m5, m4, m3, m2]
      · intro r' ha hc' hd'
        rw [reg10 r' hc' hd', g3, reg7 r' ha, reg6 r' ha, regs5, Regs.get_set_ne _ _ _ _ (Ne.symm hd'), reg4 r' hc',
          reg3 r' hd', reg2 r' hc' hd']
      · simp only [apply_chk, hap, if_pos hb, Option.map_some]
        refine ⟨?_, ?_⟩
        · rw [rip10, g4, rip7, e6, rip5, rip4, rip3, rip2, hcode]
          simp only [nswCode, hw, ↓reduceIte, ldDC, movr, ld, nxt, bytes_append, bytes_cons, bytes_nil, AI.size,
            ofNat_add64, BitVec.add_assoc, Nat.add_zero]
        · rw [rdx10, g3, rdx7, hr, zx_bin hn, sx_setWidth hn hp x, sx_setWidth hn hp y]; rfl
    · have he : ¬ sxW w.n r = r := fun h => hb (hfit.mp h)
      rw [if_pos (by simp [he])] at g4
      refine ⟨2 + n3 + n4 + 1 + 1 + n7 + 2, u9, ?_, g1, ?_, ?_, ?_⟩
      · rw [runP_add, runP_add, runP_add, runP_add, runP_add, runP_add, hr3, hr4,
          show runP p 1 u4 = u5 from rfl, show runP p 1 u5 = u6 from rfl, hr7, ← hu9]
      · rw [g2, m7, m6, m5, m4, m3, m2]
      · intro r' ha hc' hd'
        rw [g3, reg7 r' ha, reg6 r' ha, regs5, Regs.get_set_ne _ _ _ _ (Ne.symm hd'), reg4 r' hc', reg3 r' hd',
          reg2 r' hc' hd']
      · simp only [apply_chk, hap, if_neg hb, Option.map_none]
        exact g4
  · have h64 := width_eq64 w hw
    have c0 : CodeAt C p u.rip (ld .rdx .r14 (slot 0) :: ld .rcx .r14 (slot 1) :: .op (binOp o) ::
        .jccA .o C.fault :: rest) := by
      simpa [nswCode, hw, ldDC, List.append_assoc] using hc
    obtain ⟨c2, s2, m2, rdx2, rcx2, reg2, rip2⟩ := pre _ c0
    obtain ⟨s3, rip3, m3, regs3, of3⟩ := stepP_nsw ho s2 c2
    have c3 : CodeAt C p (stepP p (runP p 2 u)).rip (.jccA .o C.fault :: rest) := by rw [rip3]; exact codeAt_tail c2
    have e4 := stepP_jccA s3 c3 hF
    rw [of3, rdx2, rcx2] at e4
    have hfit : VIRL2.fitsS w.n (nswZ o (x.setWidth w.n).toInt (y.setWidth w.n).toInt) =
        VIRL2.fitsS 64 (nswZ o x.toInt y.toInt) := by
      rw [toInt_setWidth_of_eq h64 x, toInt_setWidth_of_eq h64 y, h64]
    refine ⟨2 + 1 + 1, stepP p (stepP p (runP p 2 u)), by rw [runP_add, runP_add]; rfl, by rw [e4]; exact s3,
      by rw [e4]; exact m3.trans m2, ?_, ?_⟩
    · intro r' ha hc' hd'
      simp only [e4]; rw [regs3, Regs.get_set_ne _ _ _ _ (Ne.symm hd'), reg2 r' hc' hd']
    · by_cases hb : VIRL2.fitsS w.n (nswZ o (x.setWidth w.n).toInt (y.setWidth w.n).toInt) = true
      · have hb' : VIRL2.fitsS 64 (nswZ o x.toInt y.toInt) = true := by rw [← hfit]; exact hb
        simp only [apply_chk, hap, if_pos hb, Option.map_some]
        refine ⟨?_, ?_⟩
        · rw [e4]; simp only [hb', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          rw [rip3, rip2, hcode]
          simp only [nswCode, hw, ↓reduceIte, ldDC, ld, nxt, bytes_append, bytes_cons, bytes_nil, AI.size,
            ofNat_add64, BitVec.add_assoc, Nat.add_zero]
          all_goals rfl
        · simp only [e4]; rw [regs3, Regs.get_set_same, rdx2, rcx2]
          rw [show encW (.bits w (o.ap (x.setWidth w.n) (y.setWidth w.n))) = rep (o.ap (x.setWidth w.n) (y.setWidth w.n))
            from rfl, ← zx_bin hn]
          unfold zxW; rw [if_neg hw]
      · have hb' : VIRL2.fitsS 64 (nswZ o x.toInt y.toInt) = false := by rw [← hfit]; simpa using hb
        simp only [apply_chk, hap, if_neg hb, Option.map_none]
        rw [e4]
        show (if _ then C.fault else _) = C.fault
        rw [hb']; rfl

/-- **opSim_addNsw.** `nswCode C .add w` computes `chk addNsw w`. o is read from the code. -/
theorem opSim_addNsw (C : Ctx3) (p : Program) (w : VIRL2.Width) (hF : canonical C.fault = true) :
    OpSim C p (.chk .addNsw w) :=
  opSim_nsw hF rfl (by decide) (fun a b => by simp only [VIRL2.Chk.ap, nswZ, VIRL2.Bin.ap])

/-- **opSim_subNsw.** `nswCode C .sub w` computes `chk subNsw w`. -/
theorem opSim_subNsw (C : Ctx3) (p : Program) (w : VIRL2.Width) (hF : canonical C.fault = true) :
    OpSim C p (.chk .subNsw w) :=
  opSim_nsw hF rfl (by decide) (fun a b => by simp only [VIRL2.Chk.ap, nswZ, VIRL2.Bin.ap])

/-- **opSim_mulNsw.** `nswCode C .mul w` computes `chk mulNsw w`. -/
theorem opSim_mulNsw (C : Ctx3) (p : Program) (w : VIRL2.Width) (hF : canonical C.fault = true) :
    OpSim C p (.chk .mulNsw w) :=
  opSim_nsw hF rfl (by decide) (fun a b => by simp only [VIRL2.Chk.ap, nswZ, VIRL2.Bin.ap])

/-! ## `sdiv` and `srem` (Addendum 30) -/

/-- `intMinW` and `sdivGuard` restate the guard; the emitted list is that at 0087484. -/
theorem chkCode_sdivs (C : Ctx3) (w : VIRL2.Width) :
    sdivPre C w = ldAC ++ sx w .rax ++ sx w .rcx ++
      [.op (.bin .test .q (.reg .rcx) (.reg .rcx)), .jccA .e C.fault,
       movi .rdx (BitVec.ofInt 64 (-(2 ^ (w.n - 1)))), .op (.bin .xor .q (.reg .rdx) (.reg .rax)),
       .op (.un .not .q (.reg .rcx)), .op (.bin .or .q (.reg .rdx) (.reg .rcx)), .op (.un .not .q (.reg .rcx)),
       .op (.bin .test .q (.reg .rdx) (.reg .rdx)), .jccA .e C.fault] := rfl

/-- **stepP_cqo.** `cqo`: rdx := the sign word of rax (x86lean's `step_cqto`). -/
theorem stepP_cqo {C : Ctx3} {p : Program} {s : Cpu} {l : List AI} (hs : s.stopped = false)
    (hc : CodeAt C p s.rip (.op (.cext .cqo) :: l)) :
    stepP p s = { s with regs := s.regs.set .rdx (if Value.msb .q (s.regs.get .rax) then Size.mask .q else 0), rip := nxt C s.rip (.op (.cext .cqo)) } := by
  rw [stepP_of_at hs (codeAt_head hc)]
  simp only [AI.toInstr]
  rw [step_cqto (live_of hs)]
  simp [nxt, AI.size]

/-- The signed dividend of rdx:rax, with rdx the sign word of rax, is rax's signed reading. -/
theorem dividendS_sign (x z : W) (hz : z = if Value.msb .q x then Size.mask .q else 0) :
    Value.dividendS .q z x = x.toInt := by
  subst hz
  have hu : ∀ v : W, Value.uval .q v = v.toNat := fun v => by simp [Value.uval]
  have hm1 : (Size.mask .q).msb = true := by decide
  have hm2 : (Size.mask .q).toNat = 2 ^ 64 - 1 := by decide
  have hlt := x.isLt
  unfold Value.dividendS Value.dividendU
  rw [BitVec.toInt_eq_msb_cond]
  simp only [hu, msb_q, Size.bits]
  cases hm : x.msb
  · simp
  · simp [hm1, hm2]; omega

/-- x86lean's `divPairS` at quadword width answers when rdx is rax's sign word, the divisor is non-zero, and the truncated
    quotient fits 64 signed bits. -/
theorem divPairS_q (z x y : W) (hz : z = if Value.msb .q x then Size.mask .q else 0) (hy : y ≠ 0)
    (hq1 : -2 ^ 63 ≤ x.toInt.tdiv y.toInt) (hq2 : x.toInt.tdiv y.toInt < 2 ^ 63) :
    Value.divPairS .q z x y = some (BitVec.ofInt 64 (x.toInt.tdiv y.toInt), BitVec.ofInt 64 (x.toInt.tmod y.toInt)) := by
  have hn := dividendS_sign x z hz
  have hy' : y.toInt ≠ 0 := fun e => hy (BitVec.eq_of_toInt_eq (by simpa using e))
  have h7 : (2 : Int) ^ (64 - 1) = 2 ^ 63 := rfl
  unfold Value.divPairS
  simp only [sval_q, hn]
  split
  · rename_i h; exact absurd (by simpa using h) hy'
  · split
    · rename_i h
      simp only [Size.bits, Bool.or_eq_true, decide_eq_true_eq] at h
      omega
    · simp only [Size.bits, ofNat_emod_toNat]

/-- **stepP_idiv_q.** `idiv q rcx` with rdx the sign word of rax, rcx ≠ 0 and the truncated quotient in range: rax := the
    quotient, rdx := the remainder (as `ofInt 64`); memory untouched. x86lean states only the refusal law for `idiv`; this is
    `step` unfolded where `divPairS` answers, as `stepP_div_q` is for `div`. -/
theorem stepP_idiv_q {C : Ctx3} {p : Program} {s : Cpu} {l : List AI} (hs : s.stopped = false)
    (hc : CodeAt C p s.rip (.op (.muldiv .idiv .q (.reg .rcx)) :: l))
    (hz : s.regs.get .rdx = if Value.msb .q (s.regs.get .rax) then Size.mask .q else 0)
    (hy : s.regs.get .rcx ≠ 0)
    (hq1 : -2 ^ 63 ≤ (s.regs.get .rax).toInt.tdiv (s.regs.get .rcx).toInt)
    (hq2 : (s.regs.get .rax).toInt.tdiv (s.regs.get .rcx).toInt < 2 ^ 63) :
    (stepP p s).stopped = false ∧ (stepP p s).rip = nxt C s.rip (.op (.muldiv .idiv .q (.reg .rcx))) ∧
      (stepP p s).mem = s.mem ∧
      (stepP p s).regs = (s.regs.set .rax (BitVec.ofInt 64 ((s.regs.get .rax).toInt.tdiv (s.regs.get .rcx).toInt))).set
        .rdx (BitVec.ofInt 64 ((s.regs.get .rax).toInt.tmod (s.regs.get .rcx).toInt)) := by
  have hL := live_of hs
  have hd := divPairS_q (s.regs.get .rdx) (s.regs.get .rax) (s.regs.get .rcx) hz hy hq1 hq2
  rw [stepP_of_at hs (codeAt_head hc)]
  simp only [AI.toInstr]
  simp [step, hL, hd, Cpu.getReg, Cpu.readOperand, Cpu.mdHi, Cpu.undefBit, Oracle.draw, Cpu.setFlags,
    Cpu.setMdPair, Cpu.setReg, Cpu.setRip, Value.writeView, nxt, AI.size, Cpu.stopped]

/-- **sdivGuard_run** (Addendum 30). From any state with rax = A and rcx = B: at FAULT after 2 steps when B = 0, and after 9
    when A = M and B is all ones; otherwise at the next instruction after 9 steps. Only rdx changes among the registers. -/
theorem sdivGuard_run {C : Ctx3} {p : Program} {s : Cpu} {M : W} {rest : List AI} (hs : s.stopped = false)
    (hF : canonical C.fault = true) (hc : CodeAt C p s.rip (sdivGuard C M ++ rest)) :
    ∃ n v, runP p n s = v ∧ v.stopped = false ∧ v.mem = s.mem ∧ (∀ r, r ≠ .rdx → v.regs.get r = s.regs.get r) ∧
      ((s.regs.get .rcx = 0 ∨ (s.regs.get .rax = M ∧ s.regs.get .rcx = BitVec.allOnes 64)) → v.rip = C.fault) ∧
      (¬ (s.regs.get .rcx = 0 ∨ (s.regs.get .rax = M ∧ s.regs.get .rcx = BitVec.allOnes 64)) →
        v.rip = s.rip + BitVec.ofNat 64 (bytes C (sdivGuard C M))) := by
  have hc' := hc
  simp only [sdivGuard, List.cons_append, List.nil_append] at hc'
  obtain ⟨g1, g2, g3, g4⟩ := tguard_run hs hF hc'
  rw [cc_e_logic] at g4
  by_cases hy : s.regs.get .rcx = 0
  · refine ⟨2, runP p 2 s, rfl, g1, g2, fun r _ => by rw [g3], fun _ => ?_, fun h => absurd (Or.inl hy) h⟩
    rw [g4, if_pos (by simpa using hy)]
  · set u2 := runP p 2 s with hu2
    have g4' : u2.rip = s.rip + BitVec.ofNat 64 (bytes C [.op (.bin .test .q (.reg .rcx) (.reg .rcx)), .jccA .e C.fault]) := by
      rw [g4, if_neg (by simpa using hy)]
    have c2 := codeAt_right (a := [.op (.bin .test .q (.reg .rcx) (.reg .rcx)), .jccA .e C.fault]) hc'
    rw [← g4'] at c2
    -- movi rdx M
    have e3 := stepP_movi g1 c2
    set u3 := stepP p u2 with hu3
    have h3 : u3.stopped = false := by rw [e3]; exact g1
    have c3 : CodeAt C p u3.rip (.op (.bin .xor .q (.reg .rdx) (.reg .rax)) :: .op (.un .not .q (.reg .rcx)) ::
        .op (.bin .or .q (.reg .rdx) (.reg .rcx)) :: .op (.un .not .q (.reg .rcx)) ::
        .op (.bin .test .q (.reg .rdx) (.reg .rdx)) :: .jccA .e C.fault :: rest) := by rw [e3]; exact codeAt_tail c2
    -- xor rdx, rax
    obtain ⟨f4, o4, e4⟩ := stepP_xor_rr h3 c3
    set u4 := stepP p u3 with hu4
    have h4 : u4.stopped = false := by rw [e4]; exact h3
    have c4 : CodeAt C p u4.rip (.op (.un .not .q (.reg .rcx)) :: .op (.bin .or .q (.reg .rdx) (.reg .rcx)) ::
        .op (.un .not .q (.reg .rcx)) :: .op (.bin .test .q (.reg .rdx) (.reg .rdx)) :: .jccA .e C.fault :: rest) := by
      rw [e4]; exact codeAt_tail c3
    -- not rcx
    have e5 := stepP_not h4 c4
    set u5 := stepP p u4 with hu5
    have h5 : u5.stopped = false := by rw [e5]; exact h4
    have c5 : CodeAt C p u5.rip (.op (.bin .or .q (.reg .rdx) (.reg .rcx)) :: .op (.un .not .q (.reg .rcx)) ::
        .op (.bin .test .q (.reg .rdx) (.reg .rdx)) :: .jccA .e C.fault :: rest) := by rw [e5]; exact codeAt_tail c4
    -- or rdx, rcx
    obtain ⟨f6, o6, e6⟩ := stepP_or_rr h5 c5
    set u6 := stepP p u5 with hu6
    have h6 : u6.stopped = false := by rw [e6]; exact h5
    have c6 : CodeAt C p u6.rip (.op (.un .not .q (.reg .rcx)) :: .op (.bin .test .q (.reg .rdx) (.reg .rdx)) ::
        .jccA .e C.fault :: rest) := by rw [e6]; exact codeAt_tail c5
    -- not rcx
    have e7 := stepP_not h6 c6
    set u7 := stepP p u6 with hu7
    have h7 : u7.stopped = false := by rw [e7]; exact h6
    have c7 : CodeAt C p u7.rip (.op (.bin .test .q (.reg .rdx) (.reg .rdx)) :: .jccA .e C.fault :: rest) := by
      rw [e7]; exact codeAt_tail c6
    have r3 : u3.regs = s.regs.set .rdx M := by rw [e3, g3]
    have r4 : u4.regs = u3.regs.set .rdx (u3.regs.get .rdx ^^^ u3.regs.get .rax) := by rw [e4]
    have r5 : u5.regs = u4.regs.set .rcx (~~~u4.regs.get .rcx) := by rw [e5]
    have r6 : u6.regs = u5.regs.set .rdx (u5.regs.get .rdx ||| u5.regs.get .rcx) := by rw [e6]
    have r7 : u7.regs = u6.regs.set .rcx (~~~u6.regs.get .rcx) := by rw [e7]
    have rdx7 : u7.regs.get .rdx = (M ^^^ s.regs.get .rax) ||| ~~~(s.regs.get .rcx) := by simp [r7, r6, r5, r4, r3]
    have fr7 : ∀ r, r ≠ .rdx → u7.regs.get r = s.regs.get r := by
      intro r hr
      by_cases hrc : r = .rcx
      · subst hrc; simp [r7, r6, r5, r4, r3]
      · simp [r7, r6, r5, r4, r3, Regs.get_set_ne _ _ _ _ (Ne.symm hrc), Regs.get_set_ne _ _ _ _ (Ne.symm hr)]
    have m7 : u7.mem = s.mem := by rw [e7, e6, e5, e4, e3]; exact g2
    -- test rdx, rdx; je FAULT
    obtain ⟨k1, k2, k3, k4⟩ := tguard_run h7 hF c7
    rw [cc_e_logic, rdx7] at k4
    set u9 := runP p 2 u7 with hu9
    have hrun : runP p (2 + 1 + 1 + 1 + 1 + 1 + 2) s = u9 := by
      rw [runP_add, runP_add, runP_add, runP_add, runP_add, runP_add, ← hu2, show runP p 1 u2 = u3 from rfl,
        show runP p 1 u3 = u4 from rfl, show runP p 1 u4 = u5 from rfl, show runP p 1 u5 = u6 from rfl,
        show runP p 1 u6 = u7 from rfl, ← hu9]
    refine ⟨2 + 1 + 1 + 1 + 1 + 1 + 2, u9, hrun, k1, by rw [k2, m7], fun r hr => by rw [k3, fr7 r hr], ?_, ?_⟩
    · intro hG
      have hz : (M ^^^ s.regs.get .rax) ||| ~~~(s.regs.get .rcx) = 0 :=
        (sdiv_guard_zero M _ _).mpr ((or_iff_right hy).mp hG)
      rw [k4, if_pos (decide_eq_true hz)]
    · intro hG
      have hz : ¬ ((M ^^^ s.regs.get .rax) ||| ~~~(s.regs.get .rcx) = 0) :=
        fun h => hG (Or.inr ((sdiv_guard_zero M _ _).mp h))
      rw [k4, if_neg (fun h => hz (of_decide_eq_true h)), e7, e6, e5, e4, e3, g4']
      simp only [sdivGuard, nxt, movi, bytes_cons, bytes_nil, AI.size, ofNat_add64, BitVec.add_assoc, Nat.add_zero]

/-- **opSim_divs.** `ld rax s0; ld rcx s1; sx w rax; sx w rcx; sdivGuard; cqo; idiv q rcx; post; zx w` meets the contract of
    `chk o w` when `o.ap` faults exactly at `sdivBad` and otherwise answers `zx w (g quotient remainder)`. On ANY operand words
    (no invariant), with no case on w. -/
theorem opSim_divs {C : Ctx3} {p : Program} {o : VIRL2.Chk} {w : VIRL2.Width} {post : List AI} {g : W → W → W}
    (hF : canonical C.fault = true)
    (hcode : mopCode C (.chk o w) = ldAC ++ (sx w .rax ++ (sx w .rcx ++ (sdivGuard C (intMinW w) ++
      (.op (.cext .cqo) :: .op (.muldiv .idiv .q (.reg .rcx)) :: (post ++ zx w))))))
    (hpost : QRRun C p post g)
    (hnone : ∀ a b : BitVec w.n, VIRL2.sdivBad a b = true → o.ap a b = none)
    (hsome : ∀ a b : BitVec w.n, VIRL2.sdivBad a b = false → ∃ r, o.ap a b = some r ∧
      rep r = zxW w.n (g (BitVec.ofInt 64 (a.toInt.tdiv b.toInt)) (BitVec.ofInt 64 (a.toInt.tmod b.toInt)))) :
    OpSim C p (.chk o w) := by
  intro xs cs u rest hd _ hu hc hxs
  obtain ⟨x, y, rfl, rfl⟩ := decWL_bin hd
  have hx : rd u.mem (u.regs.get .r14 + slot 0) = x := by simpa using hxs 0 (by simp)
  have hy : rd u.mem (u.regs.get .r14 + slot 1) = y := by simpa using hxs 1 (by simp)
  have hn := width_le w
  have hp := width_pos w
  have c0 : CodeAt C p u.rip (ld .rax .r14 (slot 0) :: ld .rcx .r14 (slot 1) :: (sx w .rax ++ (sx w .rcx ++
      (sdivGuard C (intMinW w) ++ (.op (.cext .cqo) :: .op (.muldiv .idiv .q (.reg .rcx)) :: (post ++ (zx w ++ rest))))))) := by
    rw [hcode] at hc; simpa [ldAC, List.append_assoc] using hc
  -- the two loads
  have e1 := stepP_ld hu c0
  set u1 := stepP p u
  have h1 : u1.stopped = false := by rw [e1]; exact hu
  have c1 : CodeAt C p u1.rip (ld .rcx .r14 (slot 1) :: (sx w .rax ++ (sx w .rcx ++ (sdivGuard C (intMinW w) ++
      (.op (.cext .cqo) :: .op (.muldiv .idiv .q (.reg .rcx)) :: (post ++ (zx w ++ rest))))))) := by
    rw [e1]; exact codeAt_tail c0
  have e2 := stepP_ld h1 c1
  set u2 := stepP p u1
  have h2 : u2.stopped = false := by rw [e2]; exact h1
  have c2 : CodeAt C p u2.rip (sx w .rax ++ (sx w .rcx ++ (sdivGuard C (intMinW w) ++
      (.op (.cext .cqo) :: .op (.muldiv .idiv .q (.reg .rcx)) :: (post ++ (zx w ++ rest)))))) := by
    rw [e2]; exact codeAt_tail c1
  have rax2 : u2.regs.get .rax = x := by rw [e2, e1]; simp [hx]
  have rcx2 : u2.regs.get .rcx = y := by rw [e2]; simp [e1, hy]
  have mem2 : u2.mem = u.mem := by rw [e2, e1]
  have reg2 : ∀ r, r ≠ .rax → r ≠ .rcx → u2.regs.get r = u.regs.get r := by
    intro r ha hc'; rw [e2, e1]; simp [Regs.get_set_ne _ _ _ _ (Ne.symm ha), Regs.get_set_ne _ _ _ _ (Ne.symm hc')]
  have hrun2 : runP p 2 u = u2 := rfl
  -- sx w rax; sx w rcx
  obtain ⟨n3, u3, hr3, s3, rip3, m3, rax3, reg3⟩ := sx_run h2 c2
  have c3 : CodeAt C p u3.rip (sx w .rcx ++ (sdivGuard C (intMinW w) ++
      (.op (.cext .cqo) :: .op (.muldiv .idiv .q (.reg .rcx)) :: (post ++ (zx w ++ rest))))) := by
    rw [rip3]; exact codeAt_right c2
  obtain ⟨n4, u4, hr4, s4, rip4, m4, rcx4, reg4⟩ := sx_run s3 c3
  have c4 : CodeAt C p u4.rip (sdivGuard C (intMinW w) ++
      (.op (.cext .cqo) :: .op (.muldiv .idiv .q (.reg .rcx)) :: (post ++ (zx w ++ rest)))) := by
    rw [rip4]; exact codeAt_right c3
  have rax4 : u4.regs.get .rax = sxW w.n x := by rw [reg4 .rax (by decide), rax3, rax2]
  have rcx4' : u4.regs.get .rcx = sxW w.n y := by rw [rcx4, reg3 .rcx (by decide), rcx2]
  -- the guard, and that it is §3's sdivBad
  obtain ⟨n5, u5, hr5, s5, m5, fr5, hbad5, hok5⟩ := sdivGuard_run s4 hF c4
  rw [rax4, rcx4'] at hbad5 hok5
  have hB0 := sx_eq_iff hn hp y 0 (0 : BitVec w.n) (by simp)
  have hAM := sx_eq_iff hn hp x (intMinW w) (BitVec.intMin w.n) (by rw [intMinW_toInt, BitVec.toInt_intMin_of_pos hp])
  have hB1 := sx_eq_iff hn hp y (BitVec.allOnes 64) (BitVec.allOnes w.n) (by simp [BitVec.toInt_allOnes, hp])
  have hG : (sxW w.n y = 0 ∨ (sxW w.n x = intMinW w ∧ sxW w.n y = BitVec.allOnes 64)) ↔
      VIRL2.sdivBad (x.setWidth w.n) (y.setWidth w.n) = true := by
    rw [hB0, hAM, hB1]; simp [VIRL2.sdivBad]
  have frame5 : ∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .rdx → u5.regs.get r = u.regs.get r := by
    intro r ha hc' hd'; rw [fr5 r hd', reg4 r hc', reg3 r ha, reg2 r ha hc']
  by_cases hb : VIRL2.sdivBad (x.setWidth w.n) (y.setWidth w.n) = true
  · refine ⟨2 + n3 + n4 + n5, u5, by rw [runP_add, runP_add, runP_add, hrun2, hr3, hr4, hr5], s5,
      by rw [m5, m4, m3, mem2], frame5, ?_⟩
    simp only [apply_chk, hnone _ _ hb, Option.map_none]
    exact hbad5 (hG.mpr hb)
  · have hb' : VIRL2.sdivBad (x.setWidth w.n) (y.setWidth w.n) = false := by simpa using hb
    have hng : ¬ (sxW w.n y = 0 ∨ (sxW w.n x = intMinW w ∧ sxW w.n y = BitVec.allOnes 64)) := fun h => hb (hG.mp h)
    have rip5 := hok5 hng
    have c5 : CodeAt C p u5.rip (.op (.cext .cqo) :: .op (.muldiv .idiv .q (.reg .rcx)) :: (post ++ (zx w ++ rest))) := by
      rw [rip5]; exact codeAt_right c4
    have rax5 : u5.regs.get .rax = sxW w.n x := by rw [fr5 .rax (by decide), rax4]
    have rcx5 : u5.regs.get .rcx = sxW w.n y := by rw [fr5 .rcx (by decide), rcx4']
    -- cqo
    have e6 := stepP_cqo s5 c5
    set u6 := stepP p u5 with hu6
    have s6 : u6.stopped = false := by rw [e6]; exact s5
    have c6 : CodeAt C p u6.rip (.op (.muldiv .idiv .q (.reg .rcx)) :: (post ++ (zx w ++ rest))) := by
      rw [e6]; exact codeAt_tail c5
    have rax6 : u6.regs.get .rax = sxW w.n x := by rw [e6]; simp [rax5]
    have rcx6 : u6.regs.get .rcx = sxW w.n y := by rw [e6]; simp [rcx5]
    have rdx6 : u6.regs.get .rdx = if Value.msb .q (u6.regs.get .rax) then Size.mask .q else 0 := by
      rw [rax6, e6]; simp [rax5]
    -- idiv: the quotient's range comes from the guard
    obtain ⟨hy0, hnm⟩ := sdivBad_false hb'
    have hq : (sxW w.n x).toInt.tdiv (sxW w.n y).toInt = ((x.setWidth w.n).sdiv (y.setWidth w.n)).toInt := by
      rw [sx_toInt hn hp, sx_toInt hn hp, BitVec.toInt_sdiv_of_ne_or_ne _ _ (sdiv_ne_or_ne hnm)]
    have hq1 := BitVec.le_toInt ((x.setWidth w.n).sdiv (y.setWidth w.n))
    have hq2 := BitVec.toInt_lt (x := (x.setWidth w.n).sdiv (y.setWidth w.n))
    have hpw := int_two_pow_le (show w.n - 1 ≤ 63 by omega)
    have hyne : sxW w.n y ≠ 0 := fun h => hy0 (hB0.mp h)
    obtain ⟨s7, rip7, m7, regs7⟩ := stepP_idiv_q s6 c6 rdx6 (by rw [rcx6]; exact hyne)
      (by rw [rax6, rcx6, hq]; omega) (by rw [rax6, rcx6, hq]; omega)
    set u7 := stepP p u6 with hu7
    have c7 : CodeAt C p u7.rip (post ++ (zx w ++ rest)) := by rw [rip7]; exact codeAt_tail c6
    obtain ⟨n8, u8, hr8, s8, rip8, m8, rdx8, reg8⟩ := hpost u7 (zx w ++ rest) s7 c7
    have c8 : CodeAt C p u8.rip (zx w ++ rest) := by rw [rip8]; exact codeAt_right c7
    obtain ⟨n9, u9, hr9, s9, rip9, m9, rdx9, reg9⟩ := zx_run s8 c8
    obtain ⟨r, hr, hrep⟩ := hsome _ _ hb'
    refine ⟨2 + n3 + n4 + n5 + 1 + 1 + n8 + n9, u9, ?_, s9, ?_, ?_, ?_⟩
    · rw [runP_add, runP_add, runP_add, runP_add, runP_add, runP_add, runP_add, hrun2, hr3, hr4, hr5,
        show runP p 1 u5 = u6 from rfl, show runP p 1 u6 = u7 from rfl, hr8, hr9]
    · rw [m9, m8, m7, show u6.mem = u5.mem by rw [e6], m5, m4, m3, mem2]
    · intro r' ha hc' hd'
      rw [reg9 r' hc' hd', reg8 r' hd', regs7, Regs.get_set_ne _ _ _ _ (Ne.symm hd'),
        Regs.get_set_ne _ _ _ _ (Ne.symm ha), e6]
      simp only [Regs.get_set_ne _ _ _ _ (Ne.symm hd')]
      exact frame5 r' ha hc' hd'
    · simp only [apply_chk, hr, Option.map_some]
      refine ⟨?_, ?_⟩
      · rw [rip9, rip8, rip7, e6, rip5, rip4, rip3, e2, e1, hcode]
        simp only [ldAC, nxt, ld, bytes_append, bytes_cons, bytes_nil, AI.size, ofNat_add64, BitVec.add_assoc,
          Nat.add_zero]
      · rw [rdx9, rdx8, regs7, Regs.get_set_same, Regs.get_set_ne _ _ _ _ (by decide : GPR.rdx ≠ GPR.rax),
          Regs.get_set_same, rax6, rcx6, sx_toInt hn hp, sx_toInt hn hp, ← hrep]; rfl

/-- **opSim_sdiv.** `sdivPre; cqo; idiv q rcx; mov q rdx, rax; zx w` computes `chk sdiv w` (`rep_sdiv`). -/
theorem opSim_sdiv (C : Ctx3) (p : Program) (w : VIRL2.Width) (hF : canonical C.fault = true) : OpSim C p (.chk .sdiv w) :=
  opSim_divs (post := [movr .rdx .rax]) (g := fun q _ => q) hF
    (by simp [mopCode, chkCode, sdivPre, List.append_assoc]) (qrRun_mov C p)
    (fun a b h => by simp [VIRL2.Chk.ap, h])
    (fun a b h => ⟨a.sdiv b, by simp [VIRL2.Chk.ap, h], rep_sdiv (width_le w) a b (sdivBad_false h).2⟩)

/-- **opSim_srem.** `sdivPre; cqo; idiv q rcx; zx w` computes `chk srem w` (`rep_srem`): the remainder is in rdx. -/
theorem opSim_srem (C : Ctx3) (p : Program) (w : VIRL2.Width) (hF : canonical C.fault = true) : OpSim C p (.chk .srem w) :=
  opSim_divs (post := []) (g := fun _ r => r) hF
    (by simp [mopCode, chkCode, sdivPre, List.append_assoc]) (qrRun_nil C p)
    (fun a b h => by simp [VIRL2.Chk.ap, h])
    (fun a b h => ⟨a.srem b, by simp [VIRL2.Chk.ap, h], rep_srem (width_le w) a b⟩)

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
    | lshr => exact opSim_lshr C p w hF
    | ashr => exact opSim_ashr C p w hF
    | udiv => exact opSim_udiv C p w hF
    | urem => exact opSim_urem C p w hF
    | subNuw => exact opSim_subNuw C p w hF
    | addNuw => exact opSim_addNuw C p w hF
    | mulNuw => exact opSim_mulNuw C p w hF
    | addNsw => exact opSim_addNsw C p w hF
    | subNsw => exact opSim_subNsw C p w hF
    | mulNsw => exact opSim_mulNsw C p w hF
    | sdiv => exact opSim_sdiv C p w hF
    | srem => exact opSim_srem C p w hF

end S3
