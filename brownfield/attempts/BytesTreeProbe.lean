/-
  STATUS-vir row 805 METHOD S, probe 1 (declared; NOT of record): S1's generic closed form for a whole program's code bytes over
  the lowering's structural size, and S2's CONTROL on hardened adler: the closed form decided by the kernel must give 973,681
  (= X86WitAdj's `bytesAdj_eq`, the flat route). Both routes under the profiler, for the kernel's time.
-/
import Brownfield.S2B.X86WitAdj

namespace Brownfield.BTP
open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB Brownfield.WRD Brownfield.S2BX Brownfield.S2BXJ

/-- S1 (generic, names no program): a whole program's code bytes are its fixed prologue's, main's structural size, and each
  table body's structural size. -/
theorem bytes_allCode (C : S3.Ctx3) (tbl : VIRC.Table) (main : VIRC.WCode) :
    S3.bytes C (S3.allCode C tbl main) =
      S3.bytes C (S3.entryStub (S3.mainAddr C) ++ S3.exitCode S3.stFault ++ S3.exitCode S3.stOvf ++ S3.exitCode S3.stRes)
      + S3.gsz C main + (tbl.zipIdx.map fun p => S3.gsz C p.1.2).sum := by
  simp only [S3.allCode, S3.bytes_append, S3.bytes_gen, S3.bytes_flatMap]

set_option profiler true in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- S2: adler's count by the TREE route. -/
theorem bytesAdj_tree : S3.bytes CAdj (S3.allCode CAdj (lower2T Γaj (eTyAj 1 ((2 : Nat) : Int)) []).2
    (lower2T Γaj (eTyAj 1 ((2 : Nat) : Int)) []).1) = 973681 := by
  rw [bytes_allCode]
  decide +kernel

set_option profiler true in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- S2's comparison: adler's count by the FLAT route (X86WitAdj's `bytesAdj_eq`, its proof as written). -/
theorem bytesAdj_flat : S3.bytes CAdj (S3.allCode CAdj (lower2T Γaj (eTyAj 1 ((2 : Nat) : Int)) []).2
    (lower2T Γaj (eTyAj 1 ((2 : Nat) : Int)) []).1) = 973681 := by
  decide +kernel

end Brownfield.BTP

#print axioms Brownfield.BTP.bytes_allCode
#print axioms Brownfield.BTP.bytesAdj_tree
