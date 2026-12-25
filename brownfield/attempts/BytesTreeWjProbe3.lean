/-
  STATUS-vir row 805 METHOD S, probe 3 (declared; NOT of record), after bf-845: the interpreter's tree count is 23,001,894
  (= bf-768's flat count; main 2,842, the one table body 22,998,833) and the needs read main 31, body 59; the kernel's
  `decide` of the bytes < 2 ^ 40 then aborted (EXIT=134, no message, under the audit's 24,000 MB cap). This probe separates
  the LOWERING from the SIZING: the buffer needs build the whole word program but no instruction list; main's size is small.
-/
import Brownfield.S2B.X86Wj
import Brownfield.X86Concrete

namespace Brownfield.BTP3
open VIRC VIRL1 VIRL2 Brownfield Brownfield.S2BS Brownfield.S2BX

def CWj : S3.Ctx3 :=
  S3.ctxOfU ilen15 (lower2T Γwj (eTyWj 1 1 4660 1 1280) []).2 (lower2T Γwj (eTyWj 1 1 4660 1 1280) []).1 base0

set_option profiler true in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- main's buffer need (the interpreter read 31). -/
theorem needMainWj : S3.needW (lower2T Γwj (eTyWj 1 1 4660 1 1280) []).1 ≤ 31 := by decide +kernel

set_option profiler true in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- main's structural size (the interpreter read 2,842). -/
theorem gszMainWj : S3.gsz CWj (lower2T Γwj (eTyWj 1 1 4660 1 1280) []).1 = 2842 := by decide +kernel

set_option profiler true in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- the table body's buffer need (the interpreter read 59): the whole body's word program, no instruction list. -/
theorem needTblWj : ∀ x ∈ (lower2T Γwj (eTyWj 1 1 4660 1 1280) []).2, S3.needW x.2 ≤ 59 := by decide +kernel

end Brownfield.BTP3

#print axioms Brownfield.BTP3.needMainWj
#print axioms Brownfield.BTP3.gszMainWj
#print axioms Brownfield.BTP3.needTblWj
