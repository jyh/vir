/-
  Rows 1000 and 1001 (PREDICTIONS-WRAPPER addendum 1, WW-R1 to WW-R3): the closed witness's controls, one elaboration, each in its own namespace.
  Each of r1, r2, r3 MUST FAIL, with one error at its own line; nothing else in the file may fail. Not imported by the library.
-/
import Brownfield.WrapWit

namespace Brownfield.WR.WitR1
open Brownfield.WR Brownfield.WR.Wit
/-- WW-R1 (WX4 at the closed call): buf at w + 4504, inside the work area. MUST FAIL. -/
theorem r1 : BufApart (wxW + BitVec.ofNat 64 4504) wxW 2 := by unfold BufApart; decide +kernel
end Brownfield.WR.WitR1

namespace Brownfield.WR.WitR2
open Brownfield.WR Brownfield.WL Brownfield.WR.Wit
/-- WW-R2: the value claimed for "ab" is zlib's crc32 of "ba". MUST FAIL. -/
theorem r2 : Brownfield.CRS.crc32Val 0 (fbW wxS.mem wxBuf wxW 2) (bB wxW) 2 = 0x2ca74a14#64 := by decide +kernel
end Brownfield.WR.WitR2

namespace Brownfield.WR.WitR3
open X86 S3 Brownfield.BH Brownfield.WR Brownfield.WR.Wit
/-- The caller's memory with the table one word high, at w + 8. -/
def memR : Mem := ((putN wxTbl (wxW + 8) Mem.empty 256).writeN wxBuf 0x6261 8).writeN wxRsp wxRet 8
set_option maxRecDepth 200000 in
/-- WW-R3: the premise's entry 1 over that memory. MUST FAIL. (bf-1189: its error's text did not print, the pretty printer's recursion depth.) -/
theorem r3 : (rd memR (wxW + BitVec.ofNat 64 (8 * 1))).toInt = tl_crc32_cv_crc_table_init.getD 1 0 := by decide +kernel
end Brownfield.WR.WitR3
