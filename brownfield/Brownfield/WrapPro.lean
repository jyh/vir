/-
  Rows 1000 and 1001 (DESIGN-WRAPPER-CODE.md, step 2): the wrapper's prologue, before the copying loop. GENERIC in the work pointer.
  - `proL`: save rbx, rbp, r12, r13, r14, r15, rsp at w + 2080; rbx := cb; [cb + 16] := envLo, [cb + 24] := stkLo; r14 := buf; r12 := env0;
    the six words of ENV; r9 := the cells; rax := 0;
  - `pro_regs`, `pro_mem`: what it leaves, the memory as three `putN` blocks (Behind.lean reads them).
-/
import Brownfield.WrapExec

namespace Brownfield.WR
open VIRC X86 S3 Brownfield.BH

/-- The registers that the wrapper saves, in the order of their cells. -/
def savReg : Nat → GPR
  | 0 => .rbx
  | 1 => .rbp
  | 2 => .r12
  | 3 => .r13
  | 4 => .r14
  | 5 => .r15
  | _ => .rsp

def proSave : List SL := .lea .r8 .rcx 2080 :: storesL .r8 savReg 7

def proSet : List SL :=
  [.lea .rbx .rcx 2048, .lea .r10 .rcx 2064, .lea .r8 .rcx 2264, .st .r10 (slot 0) .r8, .lea .r8 .rcx 4376, .st .r10 (slot 1) .r8,
   .lea .r14 .rcx 2136, .lea .r12 .rcx 4328,
   .st .r12 (slot 0) .rcx, .movi .r8 256, .st .r12 (slot 1) .r8, .lea .r9 .rcx 4504, .st .r12 (slot 2) .r9, .lea .r8 .rdx 1,
   .st .r12 (slot 3) .r8, .st .r12 (slot 4) .rdi, .st .r12 (slot 5) .rdx, .movi .rax 0]

def proL : List SL := proSave ++ proSet

/-- The two words of the control block. -/
def fcb (w : W) : Nat → W
  | 0 => w + 2264
  | _ => w + 4376

/-- The six words of ENV: scaleLay g, 256, scaleLay b, len + 1, crc, len. -/
def fenv (w crc len : W) : Nat → W
  | 0 => w
  | 1 => 256
  | 2 => w + 4504
  | 3 => len + 1
  | 4 => crc
  | _ => len

theorem savReg_ne_r8 (k : Nat) : savReg k ≠ .r8 := by
  unfold savReg; split <;> decide

set_option maxRecDepth 200000 in
theorem pro_save (C : Ctx3) (s : Cpu) :
    (execL C proSave s).mem = putN (fun k => s.regs.get (savReg k)) (s.regs.get .rcx + 2080) s.mem 7 ∧
      (execL C proSave s).regs = s.regs.set .r8 (s.regs.get .rcx + 2080) := by
  obtain ⟨h1, h2⟩ := execL_stores C .r8 savReg (SL.eff C (.lea .r8 .rcx 2080) s) 7
  refine ⟨?_, h2⟩
  show (execL C (storesL .r8 savReg 7) (SL.eff C (.lea .r8 .rcx 2080) s)).mem = _
  rw [h1]
  simp only [SL.eff, Regs.get_set_same]
  congr 1
  funext k
  exact Regs.get_set_ne _ _ _ _ (savReg_ne_r8 k).symm

set_option maxRecDepth 200000 in
theorem pro_set (C : Ctx3) (s : Cpu) :
    (execL C proSet s).mem = putN (fenv (s.regs.get .rcx) (s.regs.get .rdi) (s.regs.get .rdx)) (s.regs.get .rcx + 4328)
        (putN (fcb (s.regs.get .rcx)) (s.regs.get .rcx + 2064) s.mem 2) 6 ∧
      (execL C proSet s).regs.get .rbx = s.regs.get .rcx + 2048 ∧ (execL C proSet s).regs.get .r14 = s.regs.get .rcx + 2136 ∧
      (execL C proSet s).regs.get .r12 = s.regs.get .rcx + 4328 ∧ (execL C proSet s).regs.get .r9 = s.regs.get .rcx + 4504 ∧
      (execL C proSet s).regs.get .rax = 0 ∧ (execL C proSet s).regs.get .rcx = s.regs.get .rcx ∧
      (execL C proSet s).regs.get .rsi = s.regs.get .rsi ∧ (execL C proSet s).regs.get .rdx = s.regs.get .rdx := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [proSet, execL, SL.eff, Regs.get_set_same, Regs.get_set_ne, ne_eq, reduceCtorEq, not_false_eq_true] <;> rfl

end Brownfield.WR

#print axioms Brownfield.WR.pro_save
#print axioms Brownfield.WR.pro_set
