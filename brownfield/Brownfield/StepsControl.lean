/-
  STATUS-vir row 992 (PREDICTIONS-STEPS-CRC32): the controls NX1 to NX3. The checker REFUSES, and the kernel says so, when
  - a claim is too small by one step for one byte, in either loop;
  - the trip of 8 bytes may be entered with 7 bytes left;
  - the last loop of the program does not count down.
  The unchanged claims and the unchanged program are accepted: `cv_labels`, S2B/X86CvSteps.lean. A refusal says nothing about the program by itself.
  NX3's program does cost more than its claim: the offset still grows, so it reads on to the end of the buffer and stops in FAULT. A non-author
  reader ran it on the word machine: length 3 in a buffer of 100 cells costs 320,589, where the claim allows 25,064.
-/
import Brownfield.S2B.X86CvSteps

namespace Brownfield.NS.Control
open VIRC Brownfield.S2BX

/-- The claims with b₈ steps for a byte in the loop of 8, b₁ in the last loop, and lo₄ bytes left at least where a trip of 8 starts. -/
def claims (b₈ b₁ lo₄ : Nat) : List Ent :=
  [⟨2, 22162, b₈, 0, 2 ^ 64⟩, ⟨5, 1284, 0, 0, 2 ^ 64⟩, ⟨5, 21570, b₈, 0, 2 ^ 64⟩, ⟨5, 20575, b₈, 0, 2 ^ 64⟩, ⟨5, 19436, b₈, lo₄, 2 ^ 64⟩,
    ⟨5, 3987, b₁, 0, 7⟩, ⟨5, 2909, b₁, 0, 7⟩, ⟨5, 1655, b₁, 1, 7⟩, ⟨5, 1655, 0, 0, 2 ^ 64⟩, ⟨5, 436, 0, 0, 2 ^ 64⟩]

/-- The real claims are these, so each control below differs from them in one number. -/
theorem claims_real : claims 939 3146 8 = cvT := rfl

/-- The program with 0 in place of the constant that a 64-bit addition has: crc32_z's `len--` adds 2^64 - 1. -/
def freeze : WCode → WCode
  | .mop (.bin .add .w64) [a, .imm [_]] k => .mop (.bin .add .w64) [a, .imm [0]] (freeze k)
  | .mop q os k => .mop q os (freeze k)
  | .letE c₁ c₂ => .letE (freeze c₁) (freeze c₂)
  | .load off i k => .load off i (freeze k)
  | .store off i v k => .store off i v (freeze k)
  | .ite o c₁ c₂ => .ite o (freeze c₁) (freeze c₂)
  | .case o n₁ n₂ c₁ c₂ => .case o n₁ n₂ (freeze c₁) (freeze c₂)
  | c => c

set_option maxRecDepth 200000

/-- NX1: 938 steps for a byte in the loop of 8. -/
theorem nx1 (crc len : Int) : labels ⟨1, 0, 12, claims 938 3146 8⟩ (cvBody crc len) (claims 938 3146 8) 0 = false := by by_kernel
/-- NX1, the last loop: 3,145 for a byte. -/
theorem nx1' (crc len : Int) : labels ⟨1, 0, 12, claims 939 3145 8⟩ (cvBody crc len) (claims 939 3145 8) 0 = false := by by_kernel
/-- NX2: a trip of 8 with 7 bytes left. -/
theorem nx2 (crc len : Int) : labels ⟨1, 0, 12, claims 939 3146 7⟩ (cvBody crc len) (claims 939 3146 7) 0 = false := by by_kernel
/-- NX3: the last loop does not count down. -/
theorem nx3 (crc len : Int) : labels cvP (freeze (cvBody crc len)) cvT 0 = false := by by_kernel

end Brownfield.NS.Control

#print axioms Brownfield.NS.Control.nx1
#print axioms Brownfield.NS.Control.nx1'
#print axioms Brownfield.NS.Control.nx2
#print axioms Brownfield.NS.Control.nx3
