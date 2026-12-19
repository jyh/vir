/-
  Rows 1000 and 1001 (DESIGN-WRAPPER-CODE.md, step 1): straight-line code of the wrapper as one function. GENERIC: names no program.
  - `stepP_leaD`: `lea r, [b + d]`;
  - `SL`: the straight-line forms (st, ld, movi, lea, the loop's indexed store), `SL.eff` the effect of one, `execL` of a list;
  - `run_execL`: placed at s.rip, a list of them runs as `execL` in as many steps, stays running, and ends after its bytes;
  - `execL_stores`: n stores at `base + slot k` leave `putN` of the registers (Behind.lean), the form that its lemmas read.
-/
import Brownfield.WrapLoop

namespace Brownfield.WR
open VIRC X86 S3 Brownfield.BH

/-- `lea r, [b + d]`. -/
def leaD (r b : GPR) (d : W) : AI := .op (.lea .q r { base := some b, disp := d })

theorem stepP_leaD {C : Ctx3} {p : Program} {s : Cpu} {r b : GPR} {d : W} {l : List AI}
    (hs : s.stopped = false) (hc : CodeAt C p s.rip (leaD r b d :: l)) :
    stepP p s = { s with regs := s.regs.set r (s.regs.get b + d), rip := nxt C s.rip (leaD r b d) } := by
  rw [stepP_of_at hs (codeAt_head hc)]
  simp only [leaD, AI.toInstr]
  rw [step_lea .q r _ (live_of hs) rfl]
  simp [Value.writeView, Ea.offset, nxt, AI.size]

/-- The straight-line forms of the wrapper. -/
inductive SL where
  | st (b : GPR) (d : W) (r : GPR)
  | ld (r b : GPR) (d : W)
  | movi (r : GPR) (v : W)
  | lea (r b : GPR) (d : W)
  | stIdx

def SL.ai : SL → AI
  | .st b d r => S3.st b d r
  | .ld r b d => S3.ld r b d
  | .movi r v => S3.movi r v
  | .lea r b d => leaD r b d
  | .stIdx => Brownfield.WR.stI

/-- The effect of one. -/
def SL.eff (C : Ctx3) (i : SL) (s : Cpu) : Cpu :=
  match i with
  | .st b d r => { s with mem := s.mem.writeSize .q (s.regs.get b + d) (s.regs.get r), rip := nxt C s.rip i.ai }
  | .ld r b d => { s with regs := s.regs.set r (rd s.mem (s.regs.get b + d)), rip := nxt C s.rip i.ai }
  | .movi r v => { s with regs := s.regs.set r v, rip := nxt C s.rip i.ai }
  | .lea r b d => { s with regs := s.regs.set r (s.regs.get b + d), rip := nxt C s.rip i.ai }
  | .stIdx => { s with mem := s.mem.writeSize .q (s.regs.get .r9 + s.regs.get .rax * 8) (s.regs.get .r8), rip := nxt C s.rip i.ai }

theorem stepP_sl {C : Ctx3} {p : Program} {s : Cpu} {i : SL} {l : List AI} (hs : s.stopped = false) (hc : CodeAt C p s.rip (i.ai :: l)) :
    stepP p s = i.eff C s := by
  cases i with
  | st b d r => exact stepP_st hs hc
  | ld r b d => exact stepP_ld hs hc
  | movi r v => exact stepP_movi hs hc
  | lea r b d => exact stepP_leaD hs hc
  | stIdx => exact stepP_st_idx hs hc

theorem eff_stopped (C : Ctx3) (i : SL) (s : Cpu) : (i.eff C s).stopped = s.stopped := by cases i <;> rfl

theorem eff_rip (C : Ctx3) (i : SL) (s : Cpu) : (i.eff C s).rip = nxt C s.rip i.ai := by cases i <;> rfl

def execL (C : Ctx3) : List SL → Cpu → Cpu
  | [], s => s
  | i :: l, s => execL C l (i.eff C s)

/-- **run_execL.** -/
theorem run_execL {C : Ctx3} {p : Program} : ∀ (l : List SL) (s : Cpu), s.stopped = false → CodeAt C p s.rip (l.map SL.ai) →
    runP p l.length s = execL C l s ∧ (execL C l s).stopped = false ∧
      (execL C l s).rip = s.rip + BitVec.ofNat 64 (bytes C (l.map SL.ai))
  | [], s, hs, _ => ⟨rfl, hs, by simp [execL, bytes_nil]⟩
  | i :: l, s, hs, hc => by
    have e := stepP_sl (l := l.map SL.ai) hs hc
    have hs' : (i.eff C s).stopped = false := by rw [eff_stopped]; exact hs
    have hc' : CodeAt C p (i.eff C s).rip (l.map SL.ai) := by rw [eff_rip]; exact codeAt_tail hc
    obtain ⟨a1, a2, a3⟩ := run_execL l (i.eff C s) hs' hc'
    refine ⟨?_, a2, ?_⟩
    · show runP p (l.length + 1) s = execL C l (i.eff C s)
      rw [runP_succ, e, a1]
    · show (execL C l (i.eff C s)).rip = _
      rw [a3, eff_rip, List.map_cons, bytes_cons, nxt, BitVec.ofNat_add, BitVec.add_assoc]

theorem execL_append (C : Ctx3) : ∀ (l₁ l₂ : List SL) (s : Cpu), execL C (l₁ ++ l₂) s = execL C l₂ (execL C l₁ s)
  | [], _, _ => rfl
  | i :: l₁, l₂, s => execL_append C l₁ l₂ (i.eff C s)

/-- n stores from register b at its slots: slot k gets register f k. -/
def storesL (b : GPR) (f : Nat → GPR) : Nat → List SL
  | 0 => []
  | n + 1 => storesL b f n ++ [.st b (slot n) (f n)]

/-- They leave `putN` of the registers, and the registers as they were. -/
theorem execL_stores (C : Ctx3) (b : GPR) (f : Nat → GPR) (s : Cpu) : ∀ n,
    (execL C (storesL b f n) s).mem = putN (fun k => s.regs.get (f k)) (s.regs.get b) s.mem n ∧ (execL C (storesL b f n) s).regs = s.regs
  | 0 => ⟨rfl, rfl⟩
  | n + 1 => by
    obtain ⟨h1, h2⟩ := execL_stores C b f s n
    rw [storesL, execL_append]
    refine ⟨?_, h2⟩
    show (execL C (storesL b f n) s).mem.writeSize .q ((execL C (storesL b f n) s).regs.get b + slot n)
      ((execL C (storesL b f n) s).regs.get (f n)) = _
    rw [h1, h2]; rfl

end Brownfield.WR

#print axioms Brownfield.WR.stepP_leaD
#print axioms Brownfield.WR.stepP_sl
#print axioms Brownfield.WR.run_execL
#print axioms Brownfield.WR.execL_stores
