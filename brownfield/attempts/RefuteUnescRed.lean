/-
  STATUS-vir row 543 stage 3: the reds for RefuteUnesc.lean, written AFTER its green (bf-156) and BEFORE this file's run. Each
  `example` is a claim the instruments must REFUSE; its expected error line is pinned in attempts/UNESC-REDS.md.
-/
import Brownfield.RefuteUnesc

namespace Brownfield.SR
open VIRC VIRL1 VIRL2

-- R6: the stuck check sees a finishing run (p2 on W1, claimed stuck at p1's place).
example : stuckAt 0 2 (runIR 400 (.run (tl_unesc_fixed_mc bW1.length LuW1 0) [] [], wst bW1 LuW1)) = true := by decide

-- R7: the location is read (p1 on W1, claimed at from[3]).
example : stuckAt 0 3 (runIR 400 (.run (tl_unesc_mc bW1.length LuW1 0) [] [], wst bW1 LuW1)) = true := by decide

-- R8: the fuel binds (p1 on W1 with fuel 10: still running, so not stuck).
example : stuckB (runIR 10 (.run (tl_unesc_mc bW1.length LuW1 0) [] [], wst bW1 LuW1)) = true := by decide

-- R9: the witness store matters (p1 on W0, which T's interpreter finishes, claimed stuck).
example : stuckB (runIR 400 (.run (tl_unesc_mc bW0.length LuW0 0) [] [], wst bW0 LuW0)) = true := by decide

-- R10: the bytes check reads the bytes (W1's writes against a from holding 93, not 92, at cell 0).
example : ∀ i < bW1.length, upd (fun _ => 0) (idx 0 bW1) (i : Int) = byteF [93, 0] i := by decide

end Brownfield.SR
