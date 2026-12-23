/-
  Row 1000 (PREDICTIONS-WRAPPER, the control WX2): the byte load that SIGN-extends, beside `stepP_ldbI` (WrapLoop.lean), which zero-extends.
  GENERIC: names no program.
  - `stepP_ldbS`: `movsx r, byte [b + i]` reads one byte and sign-extends it, in x86lean's own words (`step_movx_memsrc .sign`, `Value.sext`);
  - `sext_cell_iff`: for a byte n, the sign-extended load equals the zero-extended cell (`cellOf` of WrapLoop.lean) exactly when n < 128.
  So a copying loop that loads with `movsx` writes, at every byte above 127, a cell other than `cellOf`'s (the control WX2).
-/
import Brownfield.WrapLoop

namespace Brownfield.WR
open VIRC X86 S3 Brownfield.BH

/-- `movsx r, byte [b + i]`. -/
def ldbS (r b i : GPR) : AI := .op (.movx .sign .q .b r (.mem { base := some b, index := some i, scale := .s1 }))

/-- The sign-extending byte load: one byte at `b + i`, sign-extended into r (`Value.sext` at the byte width). -/
theorem stepP_ldbS {C : Ctx3} {p : Program} {s : Cpu} {r b i : GPR} {l : List AI}
    (hs : s.stopped = false) (hc : CodeAt C p s.rip (ldbS r b i :: l)) :
    stepP p s =
      { s with regs := s.regs.set r (Value.sext .b ((s.mem.read (s.regs.get b + s.regs.get i)).setWidth 64)), rip := nxt C s.rip (ldbS r b i) } := by
  rw [stepP_of_at hs (codeAt_head hc)]
  simp only [ldbS, AI.toInstr]
  rw [step_movx_memsrc .sign .q .b r _ (live_of hs) rfl]
  simp [Ea.offset, Scale.toVal, Value.writeView, Cpu.readMem, Mem.readSize, Size.bytes, Mem.readN, nxt, AI.size]

/-- The sign-extended byte is the zero-extended one exactly for the bytes below 128. -/
theorem sext_cell_iff : ∀ n, n < 256 →
    (Value.sext .b ((BitVec.ofNat 8 n).setWidth 64) = (BitVec.ofNat 8 n).setWidth 64 ↔ n < 128) := by
  decide +kernel

end Brownfield.WR

#print axioms Brownfield.WR.stepP_ldbS
#print axioms Brownfield.WR.sext_cell_iff
