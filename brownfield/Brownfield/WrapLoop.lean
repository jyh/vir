/-
  Rows 1000 and 1001 (PREDICTIONS-WRAPPER, steps 2 and WR2): the byte load, and the loop of the wrapper that copies n bytes of a C buffer into n cells.
  GENERIC: names no program.
  - `stepP_ldbI`: `movzx r, byte [b + i]` reads one byte and zero-extends it (x86lean's `step_movx_memsrc`);
  - `copyLoop H E`: at H, while rax ≠ rdx: r8 := byte [rsi + rax]; [r9 + 8 rax] := r8; rax := rax + 1. E is where it goes when rax = rdx;
  - `copy_loop`: from rax = j, after 6 (n − j) + 2 steps, the machine is at E with rax = n, the cells j … n − 1 written (`putN` of Behind.lean),
    and every register but rax and r8 as it was. The cells must lie apart from the bytes that are read.
-/
import S3.SimRet
import Brownfield.Behind

namespace Brownfield.WR
open VIRC X86 S3 Brownfield.BH

/-- `movzx r, byte [b + i]`. -/
def ldbI (r b i : GPR) : AI := .op (.movx .zero .q .b r (.mem { base := some b, index := some i, scale := .s1 }))

theorem setWidth_and_255 (x : BitVec 8) : x.setWidth 64 &&& 255#64 = x.setWidth 64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_setWidth]
  have h1 : x.toNat % 2 ^ 64 = x.toNat := Nat.mod_eq_of_lt (by have := x.isLt; omega)
  rw [h1, show (255#64).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt x.isLt]

/-- The byte load: one byte at `b + i`, zero-extended into r. -/
theorem stepP_ldbI {C : Ctx3} {p : Program} {s : Cpu} {r b i : GPR} {l : List AI}
    (hs : s.stopped = false) (hc : CodeAt C p s.rip (ldbI r b i :: l)) :
    stepP p s = { s with regs := s.regs.set r ((s.mem.read (s.regs.get b + s.regs.get i)).setWidth 64), rip := nxt C s.rip (ldbI r b i) } := by
  rw [stepP_of_at hs (codeAt_head hc)]
  simp only [ldbI, AI.toInstr]
  rw [step_movx_memsrc .zero .q .b r _ (live_of hs) rfl]
  simp [Ea.offset, Scale.toVal, Value.writeView, Value.zext, Value.trunc, Size.mask, Cpu.readMem, Mem.readSize, Size.bytes, Mem.readN,
    setWidth_and_255, nxt, AI.size]

/-- The store of the loop: `mov [r9 + 8 rax], r8`. -/
def stI : AI := .op (.mov .q (.mem { base := some .r9, index := some .rax, scale := .s8 }) (.reg .r8))

/-- The copying loop, placed at H; E is its exit. -/
def copyLoop (H E : W) : List AI :=
  [.op (.bin .cmp .q (.reg .rax) (.reg .rdx)), .jccA .e E, ldbI .r8 .rsi .rax, stI, .op (.bin .add .q (.reg .rax) (.imm 1)), .jmpA H]

/-- Cell k of the copy: byte k at `src`, zero-extended. -/
def cellOf (m : Mem) (src : W) (k : Nat) : W := (m.read (src + BitVec.ofNat 64 k)).setWidth 64

/-- A byte apart from every word that `putN` writes reads as before. -/
theorem putN_read_byte (f : Nat → W) (a : W) (m : Mem) (b : W) : ∀ n, (∀ k, k < n → ∀ i, i < 8 → a + BitVec.ofNat 64 (8 * k) + BitVec.ofNat 64 i ≠ b) →
    (putN f a m n).read b = m.read b
  | 0, _ => rfl
  | n + 1, h => by
    show ((putN f a m n).writeN (a + BitVec.ofNat 64 (8 * n)) (f n) 8).read b = m.read b
    rw [writeN_frame _ _ b _ 8 (fun i hi => h n (by omega) i hi)]
    exact putN_read_byte f a m b n (fun k hk => h k (by omega))

theorem ofNat_mul8 (j : Nat) : BitVec.ofNat 64 j * 8 = BitVec.ofNat 64 (8 * j) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul] <;> omega

theorem ofNat_succ (j : Nat) : BitVec.ofNat 64 j + 1 = BitVec.ofNat 64 (j + 1) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add] <;> omega

/-- **copy_loop.** -/
theorem copy_loop {C : Ctx3} {p : Program} {H E : W} (hc : CodeAt C p H (copyLoop H E)) (hE : canonical E = true)
    (hH : canonical H = true) {m0 : Mem} {src dst : W} {n : Nat} (hn : 8 * n < 2 ^ 64)
    (hapart : ∀ k, k < n → ∀ k', k' < n → ∀ i, i < 8 → dst + BitVec.ofNat 64 (8 * k') + BitVec.ofNat 64 i ≠ src + BitVec.ofNat 64 k) :
    ∀ d j (s : Cpu), j + d = n → s.stopped = false → s.rip = H → s.regs.get .rax = BitVec.ofNat 64 j →
      s.regs.get .rdx = BitVec.ofNat 64 n → s.regs.get .rsi = src → s.regs.get .r9 = dst → s.mem = putN (cellOf m0 src) dst m0 j →
      (runP p (6 * d + 2) s).stopped = false ∧ (runP p (6 * d + 2) s).rip = E ∧
        (runP p (6 * d + 2) s).mem = putN (cellOf m0 src) dst m0 n ∧ (runP p (6 * d + 2) s).regs.get .rax = BitVec.ofNat 64 n ∧
        ∀ r, r ≠ .rax → r ≠ .r8 → (runP p (6 * d + 2) s).regs.get r = s.regs.get r := by

  intro d
  induction d with
  | zero =>
    intro j s hj hs hr hax hdx hsi h9 hm
    simp only [Nat.add_zero] at hj; subst hj
    have hc : CodeAt C p s.rip (copyLoop H E) := by rw [hr]; exact hc
    unfold copyLoop at hc
    have e1 := stepP_cmp_rr hs hc
    have st1 : (stepP p s).stopped = false := by rw [e1]; exact hs
    have c1 := codeAt_next (s' := stepP p s) (by rw [e1] <;> rfl) hc
    have hif : Cc.eval .e (stepP p s).flags = true := by rw [e1]; simp [cc_e_sub, hax, hdx]
    have e2 := stepP_jccA st1 c1 hE
    rw [hif] at e2; simp only [if_true] at e2
    rw [show runP p (6 * 0 + 2) s = stepP p (stepP p s) from rfl, e2]
    refine ⟨st1, rfl, ?_, ?_, fun r _ _ => ?_⟩
    · show (stepP p s).mem = _; rw [e1]; exact hm
    · show (stepP p s).regs.get .rax = _; rw [e1]; exact hax
    · show (stepP p s).regs.get r = _; rw [e1]
  | succ d ih =>
    intro j s hj hs hr hax hdx hsi h9 hm
    have hjn : j < n := by omega
    have hne : BitVec.ofNat 64 j ≠ BitVec.ofNat 64 n := by
      intro e; have := congrArg BitVec.toNat e; simp at this; omega
    have hc : CodeAt C p s.rip (copyLoop H E) := by rw [hr]; exact hc
    unfold copyLoop at hc
    -- 1. cmp rax, rdx
    have e1 := stepP_cmp_rr hs hc
    have st1 : (stepP p s).stopped = false := by rw [e1]; exact hs
    have c1 := codeAt_next (s' := stepP p s) (by rw [e1] <;> rfl) hc
    -- 2. je E, not taken
    have hif : Cc.eval .e (stepP p s).flags = false := by rw [e1]; simp [cc_e_sub, hax, hdx, hne]
    have e2 := stepP_jccA st1 c1 hE
    rw [hif] at e2; simp only [Bool.false_eq_true, if_false] at e2
    have st2 : (stepP p (stepP p s)).stopped = false := by rw [e2]; exact st1
    have c2 := codeAt_next (s' := stepP p (stepP p s)) (by rw [e2] <;> rfl) c1
    have m2 : (stepP p (stepP p s)).mem = s.mem := by rw [e2, e1]
    have r2 : (stepP p (stepP p s)).regs = s.regs := by rw [e2, e1]
    set s2 := stepP p (stepP p s) with hs2
    -- 3. movzx r8, byte [rsi + rax]
    have e3 := stepP_ldbI st2 c2
    have st3 : (stepP p s2).stopped = false := by rw [e3]; exact st2
    have c3 := codeAt_next (s' := stepP p s2) (by rw [e3] <;> rfl) c2
    set s3 := stepP p s2 with hs3
    -- 4. mov [r9 + 8 rax], r8
    have e4 := stepP_st_idx st3 c3
    have st4 : (stepP p s3).stopped = false := by rw [e4]; exact st3
    have c4 := codeAt_next (s' := stepP p s3) (by rw [e4] <;> rfl) c3
    set s4 := stepP p s3 with hs4
    -- 5. add rax, 1
    obtain ⟨g1, g2, g3, g4⟩ := stepP_add_ri1 st4 c4
    have st5 : (stepP p s4).stopped = false := by rw [g4]; exact st4
    have c5 := codeAt_next (s' := stepP p s4) g3 c4
    set s5 := stepP p s4 with hs5
    -- 6. jmp H
    have e6 := stepP_jmpA st5 c5 hH
    set s6 := stepP p s5 with hs6
    -- the state at H after one turn
    have r3 : ∀ r, r ≠ .r8 → s3.regs.get r = s.regs.get r := by
      intro r h; rw [e3]; simp only; rw [Regs.get_set_ne _ _ _ _ (Ne.symm h), r2]
    have r8v : s3.regs.get .r8 = cellOf m0 src j := by
      rw [e3]; simp only [Regs.get_set_same]
      rw [m2, r2, hsi, hax, hm, show cellOf m0 src j = (m0.read (src + BitVec.ofNat 64 j)).setWidth 64 from rfl]
      congr 1
      exact putN_read_byte _ _ _ _ j (fun k hk i hi => hapart j hjn k (by omega) i hi)
    have m3 : s3.mem = s.mem := by rw [e3]; exact m2
    have mem6 : s6.mem = putN (cellOf m0 src) dst m0 (j + 1) := by
      rw [e6]; simp only; rw [g2, e4]; simp only
      rw [r3 .r9 (by decide), r3 .rax (by decide), r8v, m3, h9, hax, hm, ofNat_mul8 j]
      rfl
    have regs6 : ∀ r, r ≠ .rax → r ≠ .r8 → s6.regs.get r = s.regs.get r := by
      intro r h1 h2
      rw [e6]; simp only; rw [g1, Regs.get_set_ne _ _ _ _ (Ne.symm h1), e4]; simp only; exact r3 r h2
    have rax6 : s6.regs.get .rax = BitVec.ofNat 64 (j + 1) := by
      rw [e6]; simp only; rw [g1, Regs.get_set_same, e4]; simp only; rw [r3 .rax (by decide), hax, ofNat_succ]
    have st6 : s6.stopped = false := by rw [e6]; exact st5
    have rip6 : s6.rip = H := by rw [e6]
    obtain ⟨f1, f2, f3, f4, f5⟩ := ih (j + 1) s6 (by omega) st6 rip6 rax6
      (by rw [regs6 .rdx (by decide) (by decide)]; exact hdx) (by rw [regs6 .rsi (by decide) (by decide)]; exact hsi)
      (by rw [regs6 .r9 (by decide) (by decide)]; exact h9) mem6
    have split : runP p (6 * (d + 1) + 2) s = runP p (6 * d + 2) s6 := by
      rw [show 6 * (d + 1) + 2 = 6 + (6 * d + 2) by omega, runP_add]; rfl
    rw [split]
    exact ⟨f1, f2, f3, f4, fun r h1 h2 => (f5 r h1 h2).trans (regs6 r h1 h2)⟩

end Brownfield.WR

#print axioms Brownfield.WR.setWidth_and_255
#print axioms Brownfield.WR.stepP_ldbI
#print axioms Brownfield.WR.putN_read_byte
#print axioms Brownfield.WR.copy_loop
