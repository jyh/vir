/-
  O95, the fixed-width layer at S3 (compiler/DECLARATIONS-S3.md, Addendum 18): one word step of `mop q os c` is simulated ONCE, for
  every class whose operator code meets the class contract `OpSim`, and `bin` and `un` meet it. The operands are evaluated as
  their concatenation (`catOf`), so `evalTo_run` covers them; the answer is pushed with `.load`'s tail (`push_tail`, lifted from
  `sim_load`). x86lean's step equations are cited, never re-proved. A separate module beside Sim3, which it imports and does not
  edit.
-/
import S3.SimApp
import S3.ModRep

namespace S3
open VIRC X86

/-! ## The step equations the first classes add (x86lean's `step_xor_reg_reg`, `step_imulr`, `step_neg_reg`, `step_not_reg`) -/

theorem stepP_xor_rr {C : Ctx3} {p : Program} {s : Cpu} {r r' : GPR} {l : List AI}
    (hs : s.stopped = false) (hc : CodeAt C p s.rip (.op (.bin .xor .q (.reg r) (.reg r')) :: l)) :
    ∃ f o, stepP p s = { s with regs := s.regs.set r (s.regs.get r ^^^ s.regs.get r'), flags := f, oracle := o, rip := nxt C s.rip (.op (.bin .xor .q (.reg r) (.reg r'))) } := by
  rw [stepP_of_at hs (codeAt_head hc)]
  simp only [AI.toInstr]
  rw [step_xor_reg_reg .q r r' (live_of hs)]
  refine ⟨Flags.logic .q (s.regs.get r ^^^ s.regs.get r') (s.oracle.bits s.oracle.cursor) s.flags,
    { s.oracle with cursor := s.oracle.cursor + 1 }, ?_⟩
  simp [Value.writeView, Cpu.getReg, nxt, AI.size]

/-- `imul q r, r'` (the two-operand form): r := the low 64 bits of r · r'. -/
theorem stepP_imul_rr {C : Ctx3} {p : Program} {s : Cpu} {r r' : GPR} {l : List AI}
    (hs : s.stopped = false) (hc : CodeAt C p s.rip (.op (.imulr .q r (.reg r') none) :: l)) :
    stepP p s = { s with regs := s.regs.set r (s.regs.get r * s.regs.get r'), flags := Flags.mulFlags (BitVec.smulOverflow (s.regs.get r) (s.regs.get r')) (s.oracle.bits s.oracle.cursor) (s.oracle.bits (s.oracle.cursor + 1)) (s.oracle.bits (s.oracle.cursor + 2)) (s.oracle.bits (s.oracle.cursor + 3)) s.flags, oracle := { s.oracle with cursor := s.oracle.cursor + 4 }, rip := nxt C s.rip (.op (.imulr .q r (.reg r') none)) } := by
  rw [stepP_of_at hs (codeAt_head hc)]
  simp only [AI.toInstr]
  rw [step_imulr .q r (.reg r') none (live_of hs) rfl rfl]
  simp [Value.writeView, Cpu.getReg, Cpu.readOperand, imulPair_q, imulOverflow_q, nxt, AI.size]

theorem stepP_neg {C : Ctx3} {p : Program} {s : Cpu} {r : GPR} {l : List AI}
    (hs : s.stopped = false) (hc : CodeAt C p s.rip (.op (.un .neg .q (.reg r)) :: l)) :
    stepP p s = { s with regs := s.regs.set r (-s.regs.get r), flags := Flags.neg .q (s.regs.get r) s.flags, rip := nxt C s.rip (.op (.un .neg .q (.reg r))) } := by
  rw [stepP_of_at hs (codeAt_head hc)]
  simp only [AI.toInstr]
  rw [step_neg_reg .q r (live_of hs)]
  simp [Value.writeView, Flags.subResult, Cpu.getReg, nxt, AI.size]

theorem stepP_not {C : Ctx3} {p : Program} {s : Cpu} {r : GPR} {l : List AI}
    (hs : s.stopped = false) (hc : CodeAt C p s.rip (.op (.un .not .q (.reg r)) :: l)) :
    stepP p s = { s with regs := s.regs.set r (~~~s.regs.get r), rip := nxt C s.rip (.op (.un .not .q (.reg r))) } := by
  rw [stepP_of_at hs (codeAt_head hc)]
  simp only [AI.toInstr]
  rw [step_not_reg .q r (live_of hs)]
  simp [Value.writeView, Cpu.getReg, nxt, AI.size]

/-! ## `zx w`: the and-mask leaves `zxW w.n` of rdx -/

theorem width_le (w : VIRL2.Width) : w.n ≤ 64 := by cases w <;> decide

/-- **zx_run.** `zx w` leaves `zxW w.n` of rdx in rdx; only rcx and rdx change among the registers; memory is untouched. -/
theorem zx_run {C : Ctx3} {p : Program} {s : Cpu} {w : VIRL2.Width} {rest : List AI}
    (hs : s.stopped = false) (hc : CodeAt C p s.rip (zx w ++ rest)) :
    ∃ n u, runP p n s = u ∧ u.stopped = false ∧ u.rip = s.rip + BitVec.ofNat 64 (bytes C (zx w)) ∧ u.mem = s.mem ∧
      u.regs.get .rdx = zxW w.n (s.regs.get .rdx) ∧ ∀ r, r ≠ .rcx → r ≠ .rdx → u.regs.get r = s.regs.get r := by
  by_cases hw : w.n < 64
  · have c0 : CodeAt C p s.rip (movi .rcx (BitVec.ofNat 64 (2 ^ w.n - 1)) :: .op (.bin .and .q (.reg .rdx) (.reg .rcx)) :: rest) := by
      simpa [zx, hw] using hc
    have e1 := stepP_movi hs c0
    set s1 := stepP p s
    have h1 : s1.stopped = false := by rw [e1]; exact hs
    have c1 : CodeAt C p s1.rip (.op (.bin .and .q (.reg .rdx) (.reg .rcx)) :: rest) := by rw [e1]; exact codeAt_tail c0
    obtain ⟨f, o, e2⟩ := stepP_and_rr h1 c1
    refine ⟨2, stepP p s1, rfl, by rw [e2]; exact h1, ?_, by rw [e2, e1], ?_, ?_⟩
    · rw [e2, e1]
      simp only [zx, hw, if_true, nxt, movi, bytes_cons, bytes_nil, AI.size, ofNat_add64, BitVec.add_assoc, Nat.add_zero]
    · rw [e2, e1]; simp [zxW, hw]
    · intro r h1' h2'; rw [e2, e1]; simp [Regs.get_set_ne _ _ _ _ (Ne.symm h1'), Regs.get_set_ne _ _ _ _ (Ne.symm h2')]
  · refine ⟨0, s, rfl, hs, by simp [zx, hw, bytes_nil], rfl, by simp [zxW, hw], fun _ _ _ => rfl⟩

/-! ## The class contract -/

/-- **OpSim** (Addendum 18): what a class's operator code must do from ANY state whose BUF slots 0… hold operand words xs that
    `decWL q.args` reads as cs: reach its end with `encW r` in rdx when `q.apply cs = some r`, or FAULT when it is `none`; memory
    untouched; registers other than rax, rcx and rdx kept. -/
def OpSim (C : Ctx3) (p : Program) (q : VIRL2.MOp) : Prop :=
  ∀ (xs : List W) (cs : List VIRL2.Const) (u : Cpu) (rest : List AI), decWL q.args xs = some cs → cs.map encW = xs →
    u.stopped = false →
    CodeAt C p u.rip (mopCode C q ++ rest) → (∀ j (h : j < xs.length), rd u.mem (u.regs.get .r14 + slot j) = xs[j]) →
    ∃ n v, runP p n u = v ∧ v.stopped = false ∧ v.mem = u.mem ∧
      (∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .rdx → v.regs.get r = u.regs.get r) ∧
      match q.apply cs with
      | some r => v.rip = u.rip + BitVec.ofNat 64 (bytes C (mopCode C q)) ∧ v.regs.get .rdx = encW r
      | none => v.rip = C.fault

theorem decWL_bin {w : VIRL2.Width} {xs : List W} {cs : List VIRL2.Const} (h : decWL [.bits w, .bits w] xs = some cs) :
    ∃ x y, xs = [x, y] ∧ cs = [.bits w (x.setWidth w.n), .bits w (y.setWidth w.n)] := by
  match xs, h with
  | [x, y], h => simp [decWL, decW] at h; exact ⟨x, y, rfl, h.symm⟩
  | [], h => simp [decWL] at h
  | [_], h => simp [decWL, decW] at h
  | _ :: _ :: _ :: _, h => simp [decWL, decW] at h

theorem decWL_un {w : VIRL2.Width} {xs : List W} {cs : List VIRL2.Const} (h : decWL [.bits w] xs = some cs) :
    ∃ x, xs = [x] ∧ cs = [.bits w (x.setWidth w.n)] := by
  match xs, h with
  | [x], h => simp [decWL, decW] at h; exact ⟨x, rfl, h.symm⟩
  | [], h => simp [decWL] at h
  | _ :: _ :: _, h => simp [decWL, decW] at h

theorem apply_bin (o : VIRL2.Bin) (w : VIRL2.Width) (a b : BitVec w.n) :
    (VIRL2.MOp.bin o w).apply [.bits w a, .bits w b] = some (.bits w (o.ap a b)) := by
  simp [VIRL2.MOp.apply, VIRL2.Const.asBits]

theorem apply_un (o : VIRL2.Un) (w : VIRL2.Width) (a : BitVec w.n) :
    (VIRL2.MOp.un o w).apply [.bits w a] = some (.bits w (o.ap a)) := by
  simp [VIRL2.MOp.apply, VIRL2.Const.asBits]

/-- **opSim_bin.** `ld rdx s0; ld rcx s1; OP q rdx, rcx; zx w` computes `bin o w` on ANY operand words (`zx_bin`). -/
theorem opSim_bin (C : Ctx3) (p : Program) (o : VIRL2.Bin) (w : VIRL2.Width) : OpSim C p (.bin o w) := by
  intro xs cs u rest hd _ hu hc hxs
  obtain ⟨x, y, rfl, rfl⟩ := decWL_bin hd
  have hx : rd u.mem (u.regs.get .r14 + slot 0) = x := by simpa using hxs 0 (by simp)
  have hy : rd u.mem (u.regs.get .r14 + slot 1) = y := by simpa using hxs 1 (by simp)
  have c0 : CodeAt C p u.rip (ld .rdx .r14 (slot 0) :: ld .rcx .r14 (slot 1) :: .op (binOp o) :: (zx w ++ rest)) := by
    simpa [mopCode, ldDC, List.append_assoc] using hc
  have e1 := stepP_ld hu c0
  set u1 := stepP p u
  have h1 : u1.stopped = false := by rw [e1]; exact hu
  have c1 : CodeAt C p u1.rip (ld .rcx .r14 (slot 1) :: .op (binOp o) :: (zx w ++ rest)) := by rw [e1]; exact codeAt_tail c0
  have e2 := stepP_ld h1 c1
  set u2 := stepP p u1
  have h2 : u2.stopped = false := by rw [e2]; exact h1
  have c2 : CodeAt C p u2.rip (.op (binOp o) :: (zx w ++ rest)) := by rw [e2]; exact codeAt_tail c1
  have rdx2 : u2.regs.get .rdx = x := by rw [e2, e1]; simp [hx]
  have rcx2 : u2.regs.get .rcx = y := by rw [e2]; simp [e1, hy]
  have mem2 : u2.mem = u.mem := by rw [e2, e1]
  have reg2 : ∀ r, r ≠ .rcx → r ≠ .rdx → u2.regs.get r = u.regs.get r := by
    intro r hc' hd'; rw [e2, e1]; simp [Regs.get_set_ne _ _ _ _ (Ne.symm hc'), Regs.get_set_ne _ _ _ _ (Ne.symm hd')]
  have hop : (stepP p u2).stopped = false ∧ (stepP p u2).rip = nxt C u2.rip (.op (binOp o)) ∧ (stepP p u2).mem = u2.mem ∧
      (stepP p u2).regs = u2.regs.set .rdx (binW o (u2.regs.get .rdx) (u2.regs.get .rcx)) := by
    cases o
    · rw [stepP_add_rr h2 c2]; exact ⟨h2, rfl, rfl, rfl⟩
    · rw [stepP_sub_rr h2 c2]; exact ⟨h2, rfl, rfl, rfl⟩
    · rw [stepP_imul_rr h2 c2]; exact ⟨h2, rfl, rfl, rfl⟩
    · obtain ⟨f, o', e⟩ := stepP_and_rr h2 c2; rw [e]; exact ⟨h2, rfl, rfl, rfl⟩
    · obtain ⟨f, o', e⟩ := stepP_or_rr h2 c2; rw [e]; exact ⟨h2, rfl, rfl, rfl⟩
    · obtain ⟨f, o', e⟩ := stepP_xor_rr h2 c2; rw [e]; exact ⟨h2, rfl, rfl, rfl⟩
  obtain ⟨hs3, hrip3, hm3, hregs3⟩ := hop
  set u3 := stepP p u2
  have c3 : CodeAt C p u3.rip (zx w ++ rest) := by rw [hrip3]; exact codeAt_tail c2
  obtain ⟨n4, u4, hr4, hs4, hrip4, hm4, hrdx4, hreg4⟩ := zx_run hs3 c3
  refine ⟨3 + n4, u4, by rw [runP_add, show runP p 3 u = u3 from rfl, hr4], hs4, by rw [hm4, hm3, mem2], ?_, ?_⟩
  · intro r ha hc' hd'
    rw [hreg4 r hc' hd', hregs3, Regs.get_set_ne _ _ _ _ (Ne.symm hd')]; exact reg2 r hc' hd'
  · simp only [apply_bin]
    refine ⟨?_, ?_⟩
    · rw [hrip4, hrip3, e2, e1]
      simp only [mopCode, ldDC, nxt, ld, bytes_append, bytes_cons, bytes_nil, AI.size, ofNat_add64, BitVec.add_assoc, Nat.add_zero]
    · rw [hrdx4, hregs3, Regs.get_set_same, rdx2, rcx2, zx_bin (width_le w)]; rfl

/-- **opSim_un.** `ld rdx s0; OP q rdx; zx w` computes `un o w` on ANY operand word (`zx_un`). -/
theorem opSim_un (C : Ctx3) (p : Program) (o : VIRL2.Un) (w : VIRL2.Width) : OpSim C p (.un o w) := by
  intro xs cs u rest hd _ hu hc hxs
  obtain ⟨x, rfl, rfl⟩ := decWL_un hd
  have hx : rd u.mem (u.regs.get .r14 + slot 0) = x := by simpa using hxs 0 (by simp)
  have c0 : CodeAt C p u.rip (ld .rdx .r14 (slot 0) :: .op (unOp o) :: (zx w ++ rest)) := by
    simpa [mopCode, List.append_assoc] using hc
  have e1 := stepP_ld hu c0
  set u1 := stepP p u
  have h1 : u1.stopped = false := by rw [e1]; exact hu
  have c1 : CodeAt C p u1.rip (.op (unOp o) :: (zx w ++ rest)) := by rw [e1]; exact codeAt_tail c0
  have rdx1 : u1.regs.get .rdx = x := by rw [e1]; simp [hx]
  have mem1 : u1.mem = u.mem := by rw [e1]
  have reg1 : ∀ r, r ≠ .rdx → u1.regs.get r = u.regs.get r := by
    intro r hd'; rw [e1]; simp [Regs.get_set_ne _ _ _ _ (Ne.symm hd')]
  have hop : (stepP p u1).stopped = false ∧ (stepP p u1).rip = nxt C u1.rip (.op (unOp o)) ∧ (stepP p u1).mem = u1.mem ∧
      (stepP p u1).regs = u1.regs.set .rdx (unW o (u1.regs.get .rdx)) := by
    cases o
    · rw [stepP_neg h1 c1]; exact ⟨h1, rfl, rfl, rfl⟩
    · rw [stepP_not h1 c1]; exact ⟨h1, rfl, rfl, rfl⟩
  obtain ⟨hs2, hrip2, hm2, hregs2⟩ := hop
  set u2 := stepP p u1
  have c2 : CodeAt C p u2.rip (zx w ++ rest) := by rw [hrip2]; exact codeAt_tail c1
  obtain ⟨n3, u3, hr3, hs3, hrip3, hm3, hrdx3, hreg3⟩ := zx_run hs2 c2
  refine ⟨2 + n3, u3, by rw [runP_add, show runP p 2 u = u2 from rfl, hr3], hs3, by rw [hm3, hm2, mem1], ?_, ?_⟩
  · intro r ha hc' hd'
    rw [hreg3 r hc' hd', hregs2, Regs.get_set_ne _ _ _ _ (Ne.symm hd')]; exact reg1 r hd'
  · simp only [apply_un]
    refine ⟨?_, ?_⟩
    · rw [hrip3, hrip2, e1]
      simp only [mopCode, nxt, ld, bytes_append, bytes_cons, bytes_nil, AI.size, ofNat_add64, BitVec.add_assoc, Nat.add_zero]
    · rw [hrdx3, hregs2, Regs.get_set_same, rdx1, zx_un (width_le w)]; rfl

/-! ## The one-operand classes (Addendum 19): `ld rdx s0`, then a tail that maps rdx by f -/

/-- From ANY state, `tl` maps rdx to `f rdx`; memory untouched; registers but rax, rcx, rdx kept. -/
def TailRun (C : Ctx3) (p : Program) (tl : List AI) (f : W → W) : Prop :=
  ∀ (u : Cpu) (rest : List AI), u.stopped = false → CodeAt C p u.rip (tl ++ rest) →
    ∃ n v, runP p n u = v ∧ v.stopped = false ∧ v.rip = u.rip + BitVec.ofNat 64 (bytes C tl) ∧ v.mem = u.mem ∧
      v.regs.get .rdx = f (u.regs.get .rdx) ∧ ∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .rdx → v.regs.get r = u.regs.get r

theorem tailRun_zx (C : Ctx3) (p : Program) (w : VIRL2.Width) : TailRun C p (zx w) (zxW w.n) := by
  intro u rest hu hc
  obtain ⟨n, v, hr, hs, hrip, hm, hrdx, hreg⟩ := zx_run hu hc
  exact ⟨n, v, hr, hs, hrip, hm, hrdx, fun r _ hc' hd' => hreg r hc' hd'⟩

theorem tailRun_nil (C : Ctx3) (p : Program) : TailRun C p [] id := by
  intro u rest hu _
  exact ⟨0, u, rfl, hu, by simp [bytes_nil], rfl, rfl, fun _ _ _ _ => rfl⟩

theorem decWL_one {b : VIRL2.BTy} {xs : List W} {cs : List VIRL2.Const} (h : decWL [b] xs = some cs) :
    ∃ x c, xs = [x] ∧ cs = [c] ∧ decW b x = some c := by
  match xs, h with
  | [x], h =>
    cases hb : decW b x with
    | none => simp [decWL, hb] at h
    | some c => simp [decWL, hb] at h; exact ⟨x, c, rfl, h.symm, hb⟩
  | [], h => simp [decWL] at h
  | x :: y :: ys, h => cases hb : decW b x <;> simp [decWL, hb] at h

/-- **opSim_ld1.** A one-operand class whose code is `ld rdx s0` then a tail mapping rdx by f meets its contract when, for every
    word S2 reads as its argument, the answer's word is f of it. -/
theorem opSim_ld1 {C : Ctx3} {p : Program} {q : VIRL2.MOp} {b : VIRL2.BTy} {tl : List AI} {f : W → W} (hargs : q.args = [b])
    (hcode : mopCode C q = ld .rdx .r14 (slot 0) :: tl) (ht : TailRun C p tl f)
    (hap : ∀ x c, decW b x = some c → encW c = x → ∃ r, q.apply [c] = some r ∧ encW r = f x) : OpSim C p q := by
  intro xs cs u rest hd hcan hu hc hxs
  rw [hargs] at hd
  obtain ⟨x, c, rfl, rfl, hdec⟩ := decWL_one hd
  have hcx : encW c = x := by simpa using hcan
  have hx : rd u.mem (u.regs.get .r14 + slot 0) = x := by simpa using hxs 0 (by simp)
  have c0 : CodeAt C p u.rip (ld .rdx .r14 (slot 0) :: (tl ++ rest)) := by rw [hcode] at hc; simpa using hc
  have e1 := stepP_ld hu c0
  set u1 := stepP p u
  have h1 : u1.stopped = false := by rw [e1]; exact hu
  have c1 : CodeAt C p u1.rip (tl ++ rest) := by rw [e1]; exact codeAt_tail c0
  have rdx1 : u1.regs.get .rdx = x := by rw [e1]; simp [hx]
  have mem1 : u1.mem = u.mem := by rw [e1]
  have reg1 : ∀ r, r ≠ .rdx → u1.regs.get r = u.regs.get r := by
    intro r hd'; rw [e1]; simp [Regs.get_set_ne _ _ _ _ (Ne.symm hd')]
  obtain ⟨n2, u2, hr2, hs2, hrip2, hm2, hrdx2, hreg2⟩ := ht u1 rest h1 c1
  obtain ⟨r, hr, henc⟩ := hap x c hdec hcx
  refine ⟨1 + n2, u2, by rw [runP_add, show runP p 1 u = u1 from rfl, hr2], hs2, by rw [hm2, mem1], ?_, ?_⟩
  · intro r' ha hc' hd'; rw [hreg2 r' ha hc' hd']; exact reg1 r' hd'
  · simp only [hr]
    refine ⟨?_, ?_⟩
    · rw [hrip2, e1, hcode]
      simp only [nxt, ld, bytes_cons, AI.size, ofNat_add64, BitVec.add_assoc]
    · rw [hrdx2, rdx1, henc]

theorem WPair.lo_le (pr : VIRL2.WPair) : pr.lo.n ≤ pr.hi.n := by cases pr <;> decide

theorem apply_trunc (pr : VIRL2.WPair) (a : BitVec pr.hi.n) :
    (VIRL2.MOp.trunc pr).apply [.bits pr.hi a] = some (.bits pr.lo (a.setWidth pr.lo.n)) := by
  simp [VIRL2.MOp.apply, VIRL2.Const.asBits]

/-- **opSim_trunc.** `ld rdx s0; zx lo` computes `trunc p` on ANY operand word (`zx_trunc`). -/
theorem opSim_trunc (C : Ctx3) (p : Program) (pr : VIRL2.WPair) : OpSim C p (.trunc pr) :=
  opSim_ld1 rfl rfl (tailRun_zx C p pr.lo) (fun x c h _ => by
    simp only [decW, Option.some.injEq] at h; subst h
    exact ⟨_, apply_trunc pr _, (zx_trunc (WPair.lo_le pr) (width_le pr.hi) x).symm⟩)

/-- **opSim_ofInt.** `ld rdx s0; zx w` computes `ofInt w` on ANY operand word (`zx_ofInt`). -/
theorem opSim_ofInt (C : Ctx3) (p : Program) (w : VIRL2.Width) : OpSim C p (.ofInt w) :=
  opSim_ld1 rfl rfl (tailRun_zx C p w) (fun x c h _ => by
    simp only [decW, Option.some.injEq] at h; subst h
    exact ⟨_, rfl, (zx_ofInt (width_le w) x).symm⟩)

/-! ## `sx` (Addendum 20): x86lean's non-zero-count shifts, then `sext` and `toIntS` -/

/-- `sar` at quadword width is `sshiftRight`: `signExt .q` is the identity. -/
theorem sar_q (v : W) (n : Nat) : Value.sar .q v n = v.sshiftRight n := by
  have hm : ~~~ (Size.mask .q) = 0#64 := by decide
  simp only [Value.sar, Value.signExt, Value.trunc_q, hm, BitVec.or_zero, ite_self]

theorem stepP_shl_imm {C : Ctx3} {p : Program} {s : Cpu} {r : GPR} {c : BitVec 8} {l : List AI}
    (hs : s.stopped = false) (hcnt : Flags.shiftCount .q c ≠ 0)
    (hc : CodeAt C p s.rip (.op (.shift .shl .q (.reg r) (.imm8 c)) :: l)) :
    ∃ f o, stepP p s = { s with regs := s.regs.set r (s.regs.get r <<< Flags.shiftCount .q c), flags := f, oracle := o, rip := nxt C s.rip (.op (.shift .shl .q (.reg r) (.imm8 c))) } := by
  rw [stepP_of_at hs (codeAt_head hc)]
  simp only [AI.toInstr]
  rw [step_shift_reg_nonzero .shl .q r c (live_of hs) hcnt]
  refine ⟨Flags.shiftFlags .shl .q (s.regs.get r) (s.regs.get r <<< Flags.shiftCount .q c) (Flags.shiftCount .q c)
    (s.oracle.bits s.oracle.cursor) (s.oracle.bits (s.oracle.cursor + 1)) (s.oracle.bits (s.oracle.cursor + 2)) s.flags,
    { s.oracle with cursor := s.oracle.cursor + 3 }, ?_⟩
  simp [Value.writeView, Cpu.getReg, nxt, AI.size]

theorem stepP_sar_imm {C : Ctx3} {p : Program} {s : Cpu} {r : GPR} {c : BitVec 8} {l : List AI}
    (hs : s.stopped = false) (hcnt : Flags.shiftCount .q c ≠ 0)
    (hc : CodeAt C p s.rip (.op (.shift .sar .q (.reg r) (.imm8 c)) :: l)) :
    ∃ f o, stepP p s = { s with regs := s.regs.set r ((s.regs.get r).sshiftRight (Flags.shiftCount .q c)), flags := f, oracle := o, rip := nxt C s.rip (.op (.shift .sar .q (.reg r) (.imm8 c))) } := by
  rw [stepP_of_at hs (codeAt_head hc)]
  simp only [AI.toInstr]
  rw [step_shift_reg_nonzero .sar .q r c (live_of hs) hcnt]
  refine ⟨Flags.shiftFlags .sar .q (s.regs.get r) (Value.sar .q (s.regs.get r) (Flags.shiftCount .q c))
    (Flags.shiftCount .q c) (s.oracle.bits s.oracle.cursor) (s.oracle.bits (s.oracle.cursor + 1))
    (s.oracle.bits (s.oracle.cursor + 2)) s.flags, { s.oracle with cursor := s.oracle.cursor + 3 }, ?_⟩
  simp [Value.writeView, Cpu.getReg, nxt, AI.size, sar_q]

theorem width_pos (w : VIRL2.Width) : 0 < w.n := by cases w <;> decide

/-- `sx`'s count: the masked count of 64 − w is 64 − w. -/
theorem sx_count (w : VIRL2.Width) : Flags.shiftCount .q (BitVec.ofNat 8 (64 - w.n)) = 64 - w.n := by cases w <;> decide

/-- **sx_run.** `sx w r` leaves `sxW w.n` of r in r; only r changes among the registers; memory is untouched. -/
theorem sx_run {C : Ctx3} {p : Program} {s : Cpu} {w : VIRL2.Width} {r : GPR} {rest : List AI}
    (hs : s.stopped = false) (hc : CodeAt C p s.rip (sx w r ++ rest)) :
    ∃ n u, runP p n s = u ∧ u.stopped = false ∧ u.rip = s.rip + BitVec.ofNat 64 (bytes C (sx w r)) ∧ u.mem = s.mem ∧
      u.regs.get r = sxW w.n (s.regs.get r) ∧ ∀ r', r' ≠ r → u.regs.get r' = s.regs.get r' := by
  by_cases hw : w.n < 64
  · have hcnt : Flags.shiftCount .q (BitVec.ofNat 8 (64 - w.n)) ≠ 0 := by rw [sx_count]; omega
    have c0 : CodeAt C p s.rip (.op (.shift .shl .q (.reg r) (.imm8 (BitVec.ofNat 8 (64 - w.n)))) ::
        .op (.shift .sar .q (.reg r) (.imm8 (BitVec.ofNat 8 (64 - w.n)))) :: rest) := by simpa [sx, hw] using hc
    obtain ⟨f1, o1, e1⟩ := stepP_shl_imm hs hcnt c0
    set s1 := stepP p s
    have h1 : s1.stopped = false := by rw [e1]; exact hs
    have c1 : CodeAt C p s1.rip (.op (.shift .sar .q (.reg r) (.imm8 (BitVec.ofNat 8 (64 - w.n)))) :: rest) := by
      rw [e1]; exact codeAt_tail c0
    obtain ⟨f2, o2, e2⟩ := stepP_sar_imm h1 hcnt c1
    refine ⟨2, stepP p s1, rfl, by rw [e2]; exact h1, ?_, by rw [e2, e1], ?_, ?_⟩
    · rw [e2, e1]
      simp only [sx, hw, if_true, nxt, bytes_cons, bytes_nil, AI.size, ofNat_add64, BitVec.add_assoc, Nat.add_zero]
    · rw [e2, e1]; simp [sxW, hw, sx_count]
    · intro r' hr; rw [e2, e1]; simp [Regs.get_set_ne _ _ _ _ (Ne.symm hr)]
  · refine ⟨0, s, rfl, hs, by simp [sx, hw, bytes_nil], rfl, by simp [sxW, hw], fun _ _ => rfl⟩

theorem tailRun_sx (C : Ctx3) (p : Program) (w : VIRL2.Width) : TailRun C p (sx w .rdx) (sxW w.n) := by
  intro u rest hu hc
  obtain ⟨n, v, hr, hs, hrip, hm, hrdx, hreg⟩ := sx_run hu hc
  exact ⟨n, v, hr, hs, hrip, hm, hrdx, fun r _ _ hd' => hreg r hd'⟩

/-- Tails compose: f₂ after f₁. -/
theorem tailRun_append {C : Ctx3} {p : Program} {t1 t2 : List AI} {f1 f2 : W → W} (h1 : TailRun C p t1 f1)
    (h2 : TailRun C p t2 f2) : TailRun C p (t1 ++ t2) (f2 ∘ f1) := by
  intro u rest hu hc
  obtain ⟨n1, v1, hr1, hs1, hrip1, hm1, hrdx1, hreg1⟩ := h1 u (t2 ++ rest) hu (by simpa [List.append_assoc] using hc)
  obtain ⟨n2, v2, hr2, hs2, hrip2, hm2, hrdx2, hreg2⟩ := h2 v1 rest hs1 (by
    rw [hrip1]; exact codeAt_right (by simpa [List.append_assoc] using hc))
  refine ⟨n1 + n2, v2, by rw [runP_add, hr1, hr2], hs2, ?_, by rw [hm2, hm1], by rw [hrdx2, hrdx1]; rfl, ?_⟩
  · rw [hrip2, hrip1]; simp only [bytes_append, ofNat_add64, BitVec.add_assoc]
  · intro r a b d; rw [hreg2 r a b d, hreg1 r a b d]

theorem apply_sext (pr : VIRL2.WPair) (a : BitVec pr.lo.n) :
    (VIRL2.MOp.sext pr).apply [.bits pr.lo a] = some (.bits pr.hi (a.signExtend pr.hi.n)) := by
  simp [VIRL2.MOp.apply, VIRL2.Const.asBits]

theorem apply_toIntS (w : VIRL2.Width) (a : BitVec w.n) :
    (VIRL2.MOp.toIntS w).apply [.bits w a] = some (.int a.toInt) := by
  simp [VIRL2.MOp.apply, VIRL2.Const.asBits]

/-- **opSim_sext.** `ld rdx s0; sx lo rdx; zx hi` computes `sext p` on ANY operand word (`zx_sext`). -/
theorem opSim_sext (C : Ctx3) (p : Program) (pr : VIRL2.WPair) : OpSim C p (.sext pr) :=
  opSim_ld1 rfl rfl (tailRun_append (tailRun_sx C p pr.lo) (tailRun_zx C p pr.hi)) (fun x c h _ => by
    simp only [decW, Option.some.injEq] at h; subst h
    exact ⟨_, apply_sext pr _, (zx_sext (width_pos pr.lo) (width_le pr.lo) (width_le pr.hi) x).symm⟩)

/-- **opSim_toIntS.** `ld rdx s0; sx w rdx` computes `toIntS w` on ANY operand word (`sx_toIntS`). -/
theorem opSim_toIntS (C : Ctx3) (p : Program) (w : VIRL2.Width) : OpSim C p (.toIntS w) :=
  opSim_ld1 rfl rfl (tailRun_sx C p w) (fun x c h _ => by
    simp only [decW, Option.some.injEq] at h; subst h
    exact ⟨_, apply_toIntS w _, (sx_toIntS (width_le w) (width_pos w) x).symm⟩)

/-! ## The classes the representation invariant opens (Addendum 21): `zext` and `toIntU`, the load alone -/

theorem apply_zext (pr : VIRL2.WPair) (a : BitVec pr.lo.n) :
    (VIRL2.MOp.zext pr).apply [.bits pr.lo a] = some (.bits pr.hi (a.setWidth pr.hi.n)) := by
  simp [VIRL2.MOp.apply, VIRL2.Const.asBits]

theorem apply_toIntU (v : VIRL2.Narrow) (a : BitVec v.w.n) :
    (VIRL2.MOp.toIntU v).apply [.bits v.w a] = some (.int (a.toNat : Int)) := by
  simp [VIRL2.MOp.apply, VIRL2.Const.asBits]

/-- **opSim_zext.** `ld rdx s0` computes `zext p` on a ZERO-EXTENDED operand word (the invariant, `rep_zext`). -/
theorem opSim_zext (C : Ctx3) (p : Program) (pr : VIRL2.WPair) : OpSim C p (.zext pr) :=
  opSim_ld1 rfl rfl (tailRun_nil C p) (fun x c h hcx => by
    simp only [decW, Option.some.injEq] at h; subst h
    exact ⟨_, apply_zext pr _, rep_zext (WPair.lo_le pr) x hcx⟩)

/-- **opSim_toIntU.** `ld rdx s0` computes `toIntU v` on a ZERO-EXTENDED operand word (the invariant, `rep_toIntU`). -/
theorem opSim_toIntU (C : Ctx3) (p : Program) (v : VIRL2.Narrow) : OpSim C p (.toIntU v) :=
  opSim_ld1 rfl rfl (tailRun_nil C p) (fun x c h hcx => by
    simp only [decW, Option.some.injEq] at h; subst h
    exact ⟨_, apply_toIntU v _, rep_toIntU x hcx⟩)

/-! ## `cmp` (Addendum 22) -/

/-- `.b` after `cmp`: x86lean's CF is the unsigned borrow. -/
theorem cc_b_sub (x y : W) (f : Flags) : Cc.eval .b (Flags.sub .q x y f) = decide (x.toNat < y.toNat) := by
  simp only [Cc.eval, Flags.sub, Flags.subCF, Value.uval, Value.trunc_q]

theorem cc_be_sub (x y : W) (f : Flags) : Cc.eval .be (Flags.sub .q x y f) = decide (x.toNat ≤ y.toNat) := by
  simp only [Cc.eval, Flags.sub, Flags.fromResult, Flags.subCF, Value.uval, Value.trunc_q, sub_zero_iff]
  by_cases h : x = y
  · subst h; simp
  · have hne : x.toNat ≠ y.toNat := fun e => h (BitVec.eq_of_toNat_eq e)
    simp only [h, decide_false, Bool.or_false, decide_eq_decide]
    constructor <;> intro <;> omega

/-- `setcc` into a zeroed rdx leaves `boolW` of the condition. -/
theorem writeView_b_bool (b : Bool) : Value.writeView .b 0 (if b then 1 else 0) = boolW b := by cases b <;> decide

theorem apply_cmp (o : VIRL2.Cmp) (w : VIRL2.Width) (a b : BitVec w.n) :
    (VIRL2.MOp.cmp o w).apply [.bits w a, .bits w b] = some (.bool (o.ap a b)) := by
  simp [VIRL2.MOp.apply, VIRL2.Const.asBits]

/-- **cmp_val.** The flag `setcc` reads, after the run's `cmp` on rax and rcx, is `cmp o w`'s answer: on zero-extended words for
    eq/ult/ule (the invariant), and on ANY words through `sx` for slt/sle. -/
theorem cmp_val (o : VIRL2.Cmp) (w : VIRL2.Width) (x y : W) (hx : (x.setWidth w.n).setWidth 64 = x)
    (hy : (y.setWidth w.n).setWidth 64 = y) (f : Flags) :
    boolW (Cc.eval (cmpCc o) (Flags.sub .q (if cmpSigned o then sxW w.n x else x) (if cmpSigned o then sxW w.n y else y) f)) =
      encW (.bool (o.ap (x.setWidth w.n) (y.setWidth w.n))) := by
  have hw := width_le w
  have hp := width_pos w
  cases o
  · simp only [cmpCc, cmpSigned, Bool.false_eq_true, ↓reduceIte, cc_e_sub, VIRL2.Cmp.ap, encW]
    rw [decide_eq_decide.mpr (canon_eq hx hy)]
  · simp only [cmpCc, cmpSigned, ↓reduceIte, cc_l_sub, VIRL2.Cmp.ap, encW, BitVec.slt_eq_decide, sx_toInt hw hp]
  · simp only [cmpCc, cmpSigned, ↓reduceIte, cc_le_sub, VIRL2.Cmp.ap, encW, BitVec.sle_eq_decide, sx_toInt hw hp]
  · simp only [cmpCc, cmpSigned, Bool.false_eq_true, ↓reduceIte, cc_b_sub, VIRL2.Cmp.ap, encW, BitVec.ult_eq_decide,
      canon_toNat hw hx, canon_toNat hw hy]
  · simp only [cmpCc, cmpSigned, Bool.false_eq_true, ↓reduceIte, cc_be_sub, VIRL2.Cmp.ap, encW, BitVec.ule_eq_decide,
      canon_toNat hw hx, canon_toNat hw hy]

/-- **opSim_cmp.** `movi rdx 0; ld rax s0; ld rcx s1; [sx w rax; sx w rcx]; cmp q rax, rcx; setcc cc dl` computes `cmp o w`
    (`cmp_val`). The run reads the sequence through `cmpSigned o`, whatever its value. -/
theorem opSim_cmp (C : Ctx3) (p : Program) (o : VIRL2.Cmp) (w : VIRL2.Width) : OpSim C p (.cmp o w) := by
  intro xs cs u rest hd hcan hu hc hxs
  obtain ⟨x, y, rfl, rfl⟩ := decWL_bin hd
  simp only [List.map_cons, List.map_nil, encW, List.cons.injEq, and_true] at hcan
  obtain ⟨hcx, hcy⟩ := hcan
  have hx : rd u.mem (u.regs.get .r14 + slot 0) = x := by simpa using hxs 0 (by simp)
  have hy : rd u.mem (u.regs.get .r14 + slot 1) = y := by simpa using hxs 1 (by simp)
  set mid : List AI := (if cmpSigned o then sx w .rax ++ sx w .rcx else []) with hmid
  have c0 : CodeAt C p u.rip (movi .rdx 0 :: ld .rax .r14 (slot 0) :: ld .rcx .r14 (slot 1) :: (mid ++
      (.op (.bin .cmp .q (.reg .rax) (.reg .rcx)) :: .op (.setcc (cmpCc o) (.reg .rdx)) :: rest))) := by
    simpa [mopCode, ldAC, hmid, List.append_assoc] using hc
  have e1 := stepP_movi hu c0
  set u1 := stepP p u
  have h1 : u1.stopped = false := by rw [e1]; exact hu
  have c1 : CodeAt C p u1.rip (ld .rax .r14 (slot 0) :: ld .rcx .r14 (slot 1) :: (mid ++
      (.op (.bin .cmp .q (.reg .rax) (.reg .rcx)) :: .op (.setcc (cmpCc o) (.reg .rdx)) :: rest))) := by
    rw [e1]; exact codeAt_tail c0
  have e2 := stepP_ld h1 c1
  set u2 := stepP p u1
  have h2 : u2.stopped = false := by rw [e2]; exact h1
  have c2 : CodeAt C p u2.rip (ld .rcx .r14 (slot 1) :: (mid ++
      (.op (.bin .cmp .q (.reg .rax) (.reg .rcx)) :: .op (.setcc (cmpCc o) (.reg .rdx)) :: rest))) := by
    rw [e2]; exact codeAt_tail c1
  have e3 := stepP_ld h2 c2
  set u3 := stepP p u2
  have h3 : u3.stopped = false := by rw [e3]; exact h2
  have c3 : CodeAt C p u3.rip (mid ++
      (.op (.bin .cmp .q (.reg .rax) (.reg .rcx)) :: .op (.setcc (cmpCc o) (.reg .rdx)) :: rest)) := by
    rw [e3]; exact codeAt_tail c2
  have rax3 : u3.regs.get .rax = x := by rw [e3, e2, e1]; simp [hx]
  have rcx3 : u3.regs.get .rcx = y := by rw [e3]; simp [e2, e1, hy]
  have rdx3 : u3.regs.get .rdx = 0 := by rw [e3, e2, e1]; simp
  have mem3 : u3.mem = u.mem := by rw [e3, e2, e1]
  have reg3 : ∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .rdx → u3.regs.get r = u.regs.get r := by
    intro r ha hc' hd'; rw [e3, e2, e1]
    simp [Regs.get_set_ne _ _ _ _ (Ne.symm ha), Regs.get_set_ne _ _ _ _ (Ne.symm hc'), Regs.get_set_ne _ _ _ _ (Ne.symm hd')]
  have hB : ∃ n v, runP p n u3 = v ∧ v.stopped = false ∧ v.rip = u3.rip + BitVec.ofNat 64 (bytes C mid) ∧ v.mem = u3.mem ∧
      v.regs.get .rax = (if cmpSigned o then sxW w.n x else x) ∧ v.regs.get .rcx = (if cmpSigned o then sxW w.n y else y) ∧
      ∀ r, r ≠ .rax → r ≠ .rcx → v.regs.get r = u3.regs.get r := by
    by_cases hs : cmpSigned o = true
    · have cm : CodeAt C p u3.rip (sx w .rax ++ (sx w .rcx ++
          (.op (.bin .cmp .q (.reg .rax) (.reg .rcx)) :: .op (.setcc (cmpCc o) (.reg .rdx)) :: rest))) := by
        simpa [hmid, hs, List.append_assoc] using c3
      obtain ⟨n1, v1, hr1, hs1, hrip1, hm1, hrax1, hreg1⟩ := sx_run h3 cm
      obtain ⟨n2, v2, hr2, hs2, hrip2, hm2, hrcx2, hreg2⟩ := sx_run hs1 (by rw [hrip1]; exact codeAt_right cm)
      refine ⟨n1 + n2, v2, by rw [runP_add, hr1, hr2], hs2, ?_, by rw [hm2, hm1], ?_, ?_, ?_⟩
      · rw [hrip2, hrip1, hmid, if_pos hs]; simp only [bytes_append, ofNat_add64, BitVec.add_assoc]
      · rw [if_pos hs, hreg2 .rax (by decide), hrax1, rax3]
      · rw [if_pos hs, hrcx2, hreg1 .rcx (by decide), rcx3]
      · intro r ha hc'; rw [hreg2 r hc', hreg1 r ha]
    · have hs' : cmpSigned o = false := by simpa using hs
      exact ⟨0, u3, rfl, h3, by simp [hmid, hs', bytes_nil], rfl, by simp [hs', rax3], by simp [hs', rcx3],
        fun _ _ _ => rfl⟩
  obtain ⟨nB, v, hrB, hsB, hripB, hmB, hraxB, hrcxB, hregB⟩ := hB
  have cv : CodeAt C p v.rip (.op (.bin .cmp .q (.reg .rax) (.reg .rcx)) :: .op (.setcc (cmpCc o) (.reg .rdx)) :: rest) := by
    rw [hripB]; exact codeAt_right c3
  have e4 := stepP_cmp_rr hsB cv
  set v1 := stepP p v
  have hv1 : v1.stopped = false := by rw [e4]; exact hsB
  have cv1 : CodeAt C p v1.rip (.op (.setcc (cmpCc o) (.reg .rdx)) :: rest) := by rw [e4]; exact codeAt_tail cv
  have e5 := stepP_setcc hv1 cv1
  set v2 := stepP p v1
  have rg1 : v1.regs = v.regs := by rw [e4]
  have fl1 : v1.flags = Flags.sub .q (v.regs.get .rax) (v.regs.get .rcx) v.flags := by rw [e4]
  have mv2 : v2.mem = v.mem := by rw [e5, e4]
  refine ⟨3 + nB + 2, v2, ?_, by rw [e5]; exact hv1, by rw [mv2, hmB, mem3], ?_, ?_⟩
  · rw [runP_add, runP_add, show runP p 3 u = u3 from rfl, hrB]; rfl
  · intro r ha hc' hd'
    rw [e5]; simp only [Regs.get_set_ne _ _ _ _ (Ne.symm hd')]
    rw [rg1, hregB r ha hc', reg3 r ha hc' hd']
  · simp only [apply_cmp]
    refine ⟨?_, ?_⟩
    · rw [show v2.rip = nxt C v1.rip (.op (.setcc (cmpCc o) (.reg .rdx))) by rw [e5],
        show v1.rip = nxt C v.rip (.op (.bin .cmp .q (.reg .rax) (.reg .rcx))) by rw [e4], hripB, e3, e2, e1]
      simp only [mopCode, ldAC, hmid, nxt, movi, ld, bytes_append, bytes_cons, bytes_nil, AI.size, ofNat_add64,
        BitVec.add_assoc, Nat.add_zero]
    · have rdx1 : v1.regs.get .rdx = 0 := by rw [rg1, hregB .rdx (by decide) (by decide), rdx3]
      have hv2 : v2.regs.get .rdx = Value.writeView .b 0 (if (cmpCc o).eval v1.flags then 1 else 0) := by
        rw [e5]; simp only [Regs.get_set_same]; rw [rdx1]
      rw [hv2, fl1, hraxB, hrcxB, writeView_b_bool]
      exact cmp_val o w x y hcx hcy _

/-- Every accepted class meets its contract (Addenda 18–22: `s3ok` names exactly the classes proved here). -/
theorem opSim_of_s3ok (C : Ctx3) (p : Program) (q : VIRL2.MOp) (hq : s3ok q = true) : OpSim C p q := by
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
  | _ => simp [s3ok] at hq

/-! ## The operands are their concatenation -/

theorem evalWL_catOf (ρ : List W) : ∀ os : List WOpd, evalWL ρ os = evalW ρ (catOf os)
  | [] => rfl
  | o :: os => by simp only [evalWL, catOf, evalW, evalWL_catOf ρ os]

/-! ## `.load`'s push tail, once -/

/-- **push_tail.** From a state reached from an R3 run state by a BUF-confined change, with the word x in rdx, at `envRoom C 1`
    and `.load`'s push followed by c's code: the run reaches c as an R3 state with x prepended, or RES with `EnvOver` for one
    word. (`sim_load`'s tail, stated once.) -/
theorem push_tail {C : Ctx3} {p : Program} {L : Lay3} (E : StepEnv C p L) {c0 c : WCode} {ρ : List W}
    {k : List (WCode × List W)} {wm : WMem} {s u : Cpu} {x : W} (hR : R3 C p L (.run c0 ρ k, wm) s)
    (hm : AgreeBuf L s.mem u.mem) (hreg : ∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .rdx → u.regs.get r = s.regs.get r)
    (hus : u.stopped = false) (hrdx : u.regs.get .rdx = x)
    (hc : CodeAt C p u.rip (envRoom C 1 ++ ([.op (.lea .q .r12 { base := some .r12, disp := -(slot 1) }), st .r12 0 .rdx] ++
      gen C (u.rip + BitVec.ofNat 64 (bytes C (envRoom C 1 ++
        [.op (.lea .q .r12 { base := some .r12, disp := -(slot 1) }), st .r12 0 .rdx]))) c))) :
    ∃ n, 0 < n ∧ (R3 C p L (.run c (x :: ρ) k, wm) (runP p n u) ∨
      (ResExit L (runP p n u) ∧ Common L wm (runP p n u) ∧ EnvOver L ρ k 1)) := by
  have hR0 := hR
  obtain ⟨_, _, hcom, hlo, _, _, _, _, _⟩ := hR
  have hX : s.regs.get .rbx = L.cb := hcom.2.1
  have hL := E.ok
  have hcb : rd u.mem (u.regs.get .rbx + 16) = L.envLo := by
    rw [hreg .rbx (by decide) (by decide) (by decide), hX, hm (L.cb + 16) (fun i' hi' => buf_cb_apart hL hi' (m := 2) (by decide))]
    exact hcom.2.2.1.2.1
  have h12 : u.regs.get .r12 = s.regs.get .r12 := hreg .r12 (by decide) (by decide) (by decide)
  obtain ⟨v, hv, hvs, hvm, hvreg, hvrip⟩ := envRoom_run hus hc hcb (by rw [h12]; exact hlo) (by decide)
    (canon_of_codeAt E E.res)
  by_cases hres : (s.regs.get .r12).toNat - L.envLo.toNat < 8 * 1
  · rw [h12, if_pos hres] at hvrip
    obtain ⟨y, hy, hRy, hcy, hov⟩ := res_exit E hR0 (fun a ha => by rw [hvm]; exact hm a ha)
      (fun r h1 h2 h3 => by rw [hvreg r h1 h2]; exact hreg r h1 h2 h3) hvs hvrip hres
    refine ⟨5 + 4, by omega, Or.inr ?_⟩
    rw [runP_add, hv, hy]; exact ⟨hRy, hcy, hov⟩
  · rw [h12, if_neg hres] at hvrip
    have cv : CodeAt C p v.rip ([.op (.lea .q .r12 { base := some .r12, disp := -(slot 1) }), st .r12 0 .rdx] ++
        gen C (u.rip + BitVec.ofNat 64 (bytes C (envRoom C 1 ++
          [.op (.lea .q .r12 { base := some .r12, disp := -(slot 1) }), st .r12 0 .rdx]))) c) := by
      rw [hvrip]; exact codeAt_right hc
    simp only [List.cons_append, List.nil_append] at cv
    have e11 := stepP_lea_dec hvs cv
    set v1 := stepP p v with hv1
    have hv1s : v1.stopped = false := by rw [e11]; exact hvs
    have cv1 := codeAt_next (s' := v1) (by rw [e11]) cv
    have e12 := stepP_st hv1s cv1
    set v2 := stepP p v1 with hv2
    have hv2s : v2.stopped = false := by rw [e12]; exact hv1s
    have cv2 := codeAt_next (s' := v2) (by rw [e12]) cv1
    have v12 : v.regs.get .r12 = s.regs.get .r12 := by rw [hvreg .r12 (by decide) (by decide), h12]
    have v1_12 : v1.regs.get .r12 = s.regs.get .r12 - slot 1 := by rw [e11]; simp [v12]
    have v1rdx : v1.regs.get .rdx = x := by
      rw [e11]; simp only [Regs.get_set_ne _ _ _ _ (show GPR.r12 ≠ GPR.rdx by decide)]
      rw [hvreg .rdx (by decide) (by decide), hrdx]
    refine ⟨5 + 2, by omega, Or.inl ?_⟩
    rw [runP_add, hv, show runP p 2 v = v2 from rfl]
    refine r3_of_prepend (ws := [x]) hL hR0 (by simp; omega) (by rw [e12]; simpa using v1_12) ?_ ?_ ?_ hv2s ?_
    · intro j hj; simp only [List.length_singleton] at hj
      have : j = 0 := by omega
      subst this
      rw [e12]; simp only [List.length_singleton, List.getElem_cons_zero]
      rw [← v1_12, show slot 0 = (0 : W) from rfl]
      rw [v1rdx]; exact rd_write_same _ _ _
    · intro a ha hb'
      simp only [List.length_singleton] at hb'
      have hap0 : VIRBridge.Apart (s.regs.get .r12 - slot 1) a := by
        have := hb' 0 (by omega); simpa [slot] using this
      rw [e12, show v1.mem = v.mem by rw [e11], v1_12, show ∀ x : W, x + 0 = x from fun x => by simp,
        rd_write_apart _ _ _ _ hap0, hvm]
      exact hm a ha
    · intro r h1 h2 h3 h4
      rw [e12, e11]; simp only [Regs.get_set_ne _ _ _ _ (Ne.symm h4)]
      rw [hvreg r h1 h2]; exact hreg r h1 h2 h3
    · have hq : v2.rip = u.rip + BitVec.ofNat 64 (bytes C (envRoom C 1 ++
          [.op (.lea .q .r12 { base := some .r12, disp := -(slot 1) }), st .r12 0 .rdx])) := by
        rw [e12, e11, hvrip]
        simp only [nxt, st, bytes_append, bytes_cons, bytes_nil, AI.size, ofNat_add64, BitVec.add_assoc, Nat.add_zero]
      have cv2' := cv2; rw [hq] at cv2'; rw [hq]; exact cv2'

/-! ## One word step: `mop` -/

theorem stepW_mop_mem {tbl : Table} {q : VIRL2.MOp} {os : List WOpd} {c : WCode} {ρ : List W} {k : List (WCode × List W)}
    {wm : WMem} {W' : WSt × WMem} (h : stepW tbl (.run (.mop q os c) ρ k, wm) = some W') : W'.2 = wm := by
  simp only [stepW] at h
  split at h <;> (try split at h) <;> (try split at h) <;> (try simp at h) <;> (try subst h) <;> rfl

/-- **sim_mop.** A word step of `mop q os c`, for a class meeting its contract `OpSim`, is simulated: the answer's word prepended
    and c reached as an R3 run state; a §3 fault as R3 `fault`; an operand overflow as R3 `ovf`; RES only with `EnvOver` for one
    word. -/
theorem sim_mop {C : Ctx3} {p : Program} {L : Lay3} (E : StepEnv C p L) {tbl : Table} {q : VIRL2.MOp} {os : List WOpd}
    {c : WCode} {ρ : List W} {k : List (WCode × List W)} {wm : WMem} {s : Cpu} (hR : R3 C p L (.run (.mop q os c) ρ k, wm) s)
    (hq : OpSim C p q) (hneed : need (catOf os) ≤ L.bufN) (hcan : MopCanon q os ρ) {W' : WSt × WMem}
    (hstep : stepW tbl (.run (.mop q os c) ρ k, wm) = some W') :
    ∃ n, 0 < n ∧ (R3 C p L W' (runP p n s) ∨ (ResExit L (runP p n s) ∧ Common L wm (runP p n s) ∧ EnvOver L ρ k 1)) := by
  have hR0 := hR
  obtain ⟨hs, hcode, hcom, hlo, hhi, hw, hfr, hsl, hocc⟩ := hR
  have hB : s.regs.get .r14 = L.buf := hcom.1
  have hL := E.ok
  set tl : List AI := [.op (.lea .q .r12 { base := some .r12, disp := -(slot 1) }), st .r12 0 .rdx] with htl
  set pre : List AI := mopPre C q os with hpre_def
  have hc0 : CodeAt C p s.rip (pre ++ gen C (s.rip + BitVec.ofNat 64 (bytes C pre)) c) := by
    have h0 := hcode; simp only [gen] at h0; exact h0
  have hc : CodeAt C p s.rip (evalTo C 0 (catOf os) ++ (mopCode C q ++ (envRoom C 1 ++ (tl ++
      gen C (s.rip + BitVec.ofNat 64 (bytes C pre)) c)))) := by
    have := hc0
    rw [show pre ++ gen C (s.rip + BitVec.ofNat 64 (bytes C pre)) c =
      evalTo C 0 (catOf os) ++ (mopCode C q ++ (envRoom C 1 ++ (tl ++ gen C (s.rip + BitVec.ofNat 64 (bytes C pre)) c))) by
        simp only [hpre_def, mopPre, evalArgs, htl, List.append_assoc]] at this
    exact this
  have hpre : EvalPre s 0 L.bufN ρ := ⟨hw, by rw [hB]; exact hL.buf_nowrap,
    fun i j _ hi hj => by rw [hB]; exact buf_env_apart hL hi hlo hhi hj⟩
  have hpost := evalTo_run (C := C) (p := p) (canon_of_codeAt E E.ovf) (catOf os) 0 s _ ρ L.bufN hs hc (by omega) hpre
  simp only [EvalPost] at hpost
  simp only [stepW, evalWL_catOf] at hstep
  cases hi : evalW ρ (catOf os) with
  | bad => rw [hi] at hstep; simp at hstep
  | ovf =>
    rw [hi] at hpost hstep
    simp only [Option.some.injEq] at hstep
    subst hstep
    obtain ⟨n1, u1, hr1, hs1, hrip1, hf1⟩ := hpost
    obtain ⟨v, hv, hRv⟩ := ovf_exit E hR0 (agree_of_frame hB hf1) hf1.2 hs1 hrip1
    exact ⟨n1 + 4, by omega, Or.inl (by rw [runP_add, hr1, hv]; exact hRv)⟩
  | ok xs =>
    rw [hi] at hpost hstep
    dsimp only at hstep
    obtain ⟨n1, u1, hr1, hs1, hrip1, hw1, hf1⟩ := hpost
    cases hd : decWL q.args xs with
    | none => rw [hd] at hstep; simp at hstep
    | some cs =>
      rw [hd] at hstep
      dsimp only at hstep
      have ag1 : AgreeBuf L s.mem u1.mem := agree_of_frame hB hf1
      have hB1 : u1.regs.get .r14 = L.buf := by rw [hf1.2 .r14 (by decide) (by decide) (by decide), hB]
      have c1 : CodeAt C p u1.rip (mopCode C q ++ (envRoom C 1 ++ (tl ++ gen C (s.rip + BitVec.ofNat 64 (bytes C pre)) c))) := by
        rw [hrip1]; exact codeAt_right hc
      have hxs : ∀ j (h : j < xs.length), rd u1.mem (u1.regs.get .r14 + slot j) = xs[j] := by
        intro j hj; rw [hB1, ← hB]; have := (wordsAt_slot.mp hw1) j hj; simpa using this
      obtain ⟨n2, u2, hr2, hs2, hm2, hreg2, hres⟩ :=
        hq xs cs u1 _ hd (hcan xs cs ((evalWL_catOf ρ os).trans hi) hd) hs1 c1 hxs
      have ag2 : AgreeBuf L s.mem u2.mem := by rw [hm2]; exact ag1
      have reg2 : ∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .rdx → u2.regs.get r = s.regs.get r :=
        fun r a b d => by rw [hreg2 r a b d]; exact hf1.2 r a b d
      cases ha : q.apply cs with
      | none =>
        rw [ha] at hstep hres
        simp only [Option.some.injEq] at hstep
        subst hstep
        obtain ⟨v, hv, hRv⟩ := fault_exit E hR0 ag2 reg2 hs2 hres
        exact ⟨n1 + n2 + 4, by omega, Or.inl (by rw [runP_add, runP_add, hr1, hr2, hv]; exact hRv)⟩
      | some r =>
        rw [ha] at hstep hres
        simp only [Option.some.injEq] at hstep
        subst hstep
        obtain ⟨hrip2, hrdx2⟩ := hres
        have haddr : s.rip + BitVec.ofNat 64 (bytes C pre) = u2.rip + BitVec.ofNat 64 (bytes C (envRoom C 1 ++ tl)) := by
          rw [hrip2, hrip1, hpre_def]
          simp only [mopPre, evalArgs, htl, bytes_append, ofNat_add64, BitVec.add_assoc]
        have c2 : CodeAt C p u2.rip (envRoom C 1 ++ (tl ++ gen C (u2.rip + BitVec.ofNat 64 (bytes C (envRoom C 1 ++ tl))) c)) := by
          rw [← haddr, hrip2]; exact codeAt_right c1
        obtain ⟨n3, hn3, h3⟩ := push_tail E hR0 ag2 reg2 hs2 hrdx2 c2
        refine ⟨n1 + n2 + n3, by omega, ?_⟩
        rw [runP_add, runP_add, hr1, hr2]; exact h3

end S3
