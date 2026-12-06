/-
  STATUS-vir row 805 METHOD S, probe 4 (declared; NOT of record): bf-845's kernel theorem ALONE (no `#eval`), built with
  `saltbuild --cap 43000` (the lock's memory law), to tell a memory wall at the audit's default 24,000 MB cap from any other.
  bf-846 showed the kernel builds the whole's word program and its buffer needs in seconds; the abort is in the sizing.
-/
import Brownfield.S2B.X86Wj
import Brownfield.X86Concrete

namespace Brownfield.BTP4
open VIRC VIRL1 VIRL2 Brownfield Brownfield.S2BS Brownfield.S2BX

/-- S1 (generic; probe 1's statement and proof, bf-843). -/
theorem bytes_allCode (C : S3.Ctx3) (tbl : VIRC.Table) (main : VIRC.WCode) :
    S3.bytes C (S3.allCode C tbl main) =
      S3.bytes C (S3.entryStub (S3.mainAddr C) ++ S3.exitCode S3.stFault ++ S3.exitCode S3.stOvf ++ S3.exitCode S3.stRes)
      + S3.gsz C main + (tbl.zipIdx.map fun p => S3.gsz C p.1.2).sum := by
  simp only [S3.allCode, S3.bytes_append, S3.bytes_gen, S3.bytes_flatMap]

def CWj : S3.Ctx3 :=
  S3.ctxOfU ilen15 (lower2T Γwj (eTyWj 1 1 4660 1 1280) []).2 (lower2T Γwj (eTyWj 1 1 4660 1 1280) []).1 base0

set_option profiler true in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- bf-845's theorem: the whole's code bytes are under 2 ^ 40, decided by the kernel on the tree at the real context. -/
theorem bytesWj_lt : S3.bytes CWj (S3.allCode CWj (lower2T Γwj (eTyWj 1 1 4660 1 1280) []).2
    (lower2T Γwj (eTyWj 1 1 4660 1 1280) []).1) < 2 ^ 40 := by
  rw [bytes_allCode]
  decide +kernel

end Brownfield.BTP4

#print axioms Brownfield.BTP4.bytesWj_lt
