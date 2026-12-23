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
  | 6 => .rsp
  | _ => .r9

/-- The prologue's first instruction: r9 := the caller's return address, at [rsp]; it is saved as the eighth register (DESIGN-WRAPPER-CODE.md, step 5). -/
def proLd : SL := .ld .r9 .rsp (BitVec.ofNat 64 0)
def proSave0 : List SL := .lea .r8 .rcx (BitVec.ofNat 64 2080) :: storesL .r8 savReg 8
def proSave : List SL := proLd :: proSave0
/-- The registers after `proLd`. -/
def rS (s : Cpu) : Regs := s.regs.set .r9 (rd s.mem (s.regs.get .rsp + BitVec.ofNat 64 0))

theorem rS_ne {s : Cpu} {r : GPR} (h : r ≠ .r9) : (rS s).get r = s.regs.get r := Regs.get_set_ne _ _ _ _ (Ne.symm h)

def proSet : List SL :=
  [.lea .rbx .rcx (BitVec.ofNat 64 2048), .lea .r10 .rcx (BitVec.ofNat 64 2064), .lea .r8 .rcx (BitVec.ofNat 64 2264), .st .r10 (slot 0) .r8, .lea .r8 .rcx (BitVec.ofNat 64 4376), .st .r10 (slot 1) .r8,
   .lea .r14 .rcx (BitVec.ofNat 64 2144), .lea .r12 .rcx (BitVec.ofNat 64 4328),
   .st .r12 (slot 0) .rcx, .movi .r8 (BitVec.ofNat 64 256), .st .r12 (slot 1) .r8, .lea .r9 .rcx (BitVec.ofNat 64 4504), .st .r12 (slot 2) .r9, .lea .r8 .rdx (BitVec.ofNat 64 1),
   .st .r12 (slot 3) .r8, .st .r12 (slot 4) .rdi, .st .r12 (slot 5) .rdx, .movi .rax (BitVec.ofNat 64 0)]

def proL : List SL := proSave ++ proSet

/-- The two words of the control block. -/
def fcb (w : W) : Nat → W
  | 0 => w + BitVec.ofNat 64 2264
  | _ => w + BitVec.ofNat 64 4376

/-- The six words of ENV: scaleLay g, 256, scaleLay b, len + 1, crc, len. -/
def fenv (w crc len : W) : Nat → W
  | 0 => w
  | 1 => BitVec.ofNat 64 256
  | 2 => w + BitVec.ofNat 64 4504
  | 3 => len + BitVec.ofNat 64 1
  | 4 => crc
  | _ => len

theorem savReg_ne_r8 (k : Nat) : savReg k ≠ .r8 := by
  unfold savReg; split <;> decide

set_option maxRecDepth 200000 in
theorem pro_save0 (C : Ctx3) (s : Cpu) :
    (execL C proSave0 s).mem = putN (fun k => s.regs.get (savReg k)) (s.regs.get .rcx + BitVec.ofNat 64 2080) s.mem 8 ∧
      (execL C proSave0 s).regs = s.regs.set .r8 (s.regs.get .rcx + BitVec.ofNat 64 2080) := by
  obtain ⟨h1, h2⟩ := execL_stores C .r8 savReg (SL.eff C (.lea .r8 .rcx (BitVec.ofNat 64 2080)) s) 8
  refine ⟨?_, h2⟩
  show (execL C (storesL .r8 savReg 8) (SL.eff C (.lea .r8 .rcx (BitVec.ofNat 64 2080)) s)).mem = _
  rw [h1]
  simp only [SL.eff, Regs.get_set_same]
  congr 1
  funext k
  exact Regs.get_set_ne _ _ _ _ (savReg_ne_r8 k).symm

/-- **pro_save.** The eight saves, the eighth the return address that `proLd` read. -/
theorem pro_save (C : Ctx3) (s : Cpu) :
    (execL C proSave s).mem = putN (fun k => (rS s).get (savReg k)) (s.regs.get .rcx + BitVec.ofNat 64 2080) s.mem 8 ∧
      (execL C proSave s).regs = (rS s).set .r8 (s.regs.get .rcx + BitVec.ofNat 64 2080) := by
  obtain ⟨h1, h2⟩ := pro_save0 C (proLd.eff C s)
  have hx : (proLd.eff C s).regs.get .rcx = s.regs.get .rcx := rS_ne (by decide)
  rw [hx] at h1 h2
  exact ⟨h1, h2⟩

set_option maxRecDepth 200000 in
theorem pro_set (C : Ctx3) (s : Cpu) :
    (execL C proSet s).mem = putN (fenv (s.regs.get .rcx) (s.regs.get .rdi) (s.regs.get .rdx)) (s.regs.get .rcx + BitVec.ofNat 64 4328)
        (putN (fcb (s.regs.get .rcx)) (s.regs.get .rcx + BitVec.ofNat 64 2064) s.mem 2) 6 ∧
      (execL C proSet s).regs.get .rbx = s.regs.get .rcx + BitVec.ofNat 64 2048 ∧ (execL C proSet s).regs.get .r14 = s.regs.get .rcx + BitVec.ofNat 64 2144 ∧
      (execL C proSet s).regs.get .r12 = s.regs.get .rcx + BitVec.ofNat 64 4328 ∧ (execL C proSet s).regs.get .r9 = s.regs.get .rcx + BitVec.ofNat 64 4504 ∧
      (execL C proSet s).regs.get .rax = BitVec.ofNat 64 0 ∧ (execL C proSet s).regs.get .rcx = s.regs.get .rcx ∧
      (execL C proSet s).regs.get .rsi = s.regs.get .rsi ∧ (execL C proSet s).regs.get .rdx = s.regs.get .rdx := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [proSet, execL, SL.eff, Regs.get_set_same, Regs.get_set_ne, ne_eq, reduceCtorEq, not_false_eq_true] <;> rfl

end Brownfield.WR

#print axioms Brownfield.WR.pro_save
#print axioms Brownfield.WR.pro_set
