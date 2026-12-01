/-
  MUTANT SimChk-ashrnosx-thm (row 507, 109th head; DECLARATIONS-S3 Addendum 25, stage 2): S3/SimChk.lean with ONE change:
  `opSim_ashr` reads Lower3-ashrnosx's code (pre = [], f = id). Swapped in with Lower3-ashrnosx for one logged build; restored from
  git's index after it.
  PREDICTED (Addendum 25, before the build): red at `chkCode_shifts` and at `opSim_ashr`'s value equation only.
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
  -- MUTANT (stage 2): the theorem reads the mutated code, with no `sx` (pre = [], f = id); the value lemma is unchanged.
  opSim_shift (k := .sar) (pre := []) (f := id) hF (by simp [mopCode, chkCode, List.append_assoc])
    (rdxRun_nil C p)
    (fun a b hb => by simp [VIRL2.Chk.ap, hb])
    (fun x b _ hb => ⟨(x.setWidth w.n).sshiftRight b.toNat, by simp [VIRL2.Chk.ap, hb],
      (zx_ashr (width_pos w) (width_le w) x b.toNat).symm⟩)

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
    | _ => simp [s3ok] at hq

end S3
