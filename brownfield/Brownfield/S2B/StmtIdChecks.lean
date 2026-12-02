/-
  STATUS-vir row 583 step 2 (PREDICTIONS-STMT-ID ID2, ID3): the four x86 statements against G by machine, and the control.
  Each `#stmt_id` passes only if the program's statement IS G's at its own arguments, up to ONE rewrite of VRel's value argument
  (the program's value for G's bound `w`), compared syntactically after unification (Brownfield/StmtId.lean).
  - C3 (RESULTS-S2B-COMPOSE, read by eye until now): crc32_x86.
  - SX3 (PREDICTIONS-STRLCPY-X86): strlcpy_x86.
  - UX3 (PREDICTIONS-SUDO-D6-X86): unesc_x86.
  - AX2 (PREDICTIONS-ADLER-X86): adler_x86.
  - R3, the control: G against itself, the allowance off.
-/
import Brownfield.StmtId
import Brownfield.S2B.X86GenCS
import Brownfield.S2B.X86Av

#stmt_id S3.B.G.compile_x86_noovf Brownfield.S2BX.crc32_x86
#stmt_id S3.B.G.compile_x86_noovf Brownfield.S2BX.strlcpy_x86
#stmt_id S3.B.G.compile_x86_noovf Brownfield.S2BX.unesc_x86
#stmt_id S3.B.G.compile_x86_noovf Brownfield.S2BX.adler_x86
#stmt_id S3.B.G.compile_x86_noovf S3.B.G.compile_x86_noovf noallow
