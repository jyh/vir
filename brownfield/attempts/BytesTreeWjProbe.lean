/-
  STATUS-vir row 805 METHOD S, probe 2 (declared; NOT of record): the WHOLE of c-ares (`eTyWj 1 1 4660 1 1280`, bf-768's
  arguments) at ilen15 and base0. (a) the interpreter's count by the TREE route (no flat list), with main's and the table's
  buffer needs; (b) the kernel: the bytes < 2 ^ 40 through S1's closed form, under the profiler.
-/
import Brownfield.S2B.X86Wj
import Brownfield.X86Concrete

namespace Brownfield.BTP2
open VIRC VIRL1 VIRL2 Brownfield Brownfield.S2BS Brownfield.S2BX

/-- S1 (generic; probe 1's statement and proof, bf-843). -/
theorem bytes_allCode (C : S3.Ctx3) (tbl : VIRC.Table) (main : VIRC.WCode) :
    S3.bytes C (S3.allCode C tbl main) =
      S3.bytes C (S3.entryStub (S3.mainAddr C) ++ S3.exitCode S3.stFault ++ S3.exitCode S3.stOvf ++ S3.exitCode S3.stRes)
      + S3.gsz C main + (tbl.zipIdx.map fun p => S3.gsz C p.1.2).sum := by
  simp only [S3.allCode, S3.bytes_append, S3.bytes_gen, S3.bytes_flatMap]

def CWj : S3.Ctx3 :=
  S3.ctxOfU ilen15 (lower2T Γwj (eTyWj 1 1 4660 1 1280) []).2 (lower2T Γwj (eTyWj 1 1 4660 1 1280) []).1 base0

/-- The closed form's three parts: the prologue, main's structural size, the table bodies' structural sizes. -/
def partsWj : Nat × Nat × List Nat :=
  (S3.bytes CWj (S3.entryStub (S3.mainAddr CWj) ++ S3.exitCode S3.stFault ++ S3.exitCode S3.stOvf ++ S3.exitCode S3.stRes),
   S3.gsz CWj (lower2T Γwj (eTyWj 1 1 4660 1 1280) []).1,
   ((lower2T Γwj (eTyWj 1 1 4660 1 1280) []).2.zipIdx.map fun p => S3.gsz CWj p.1.2))

/-- main's buffer need and each table body's. -/
def needsWj : Nat × List Nat :=
  (S3.needW (lower2T Γwj (eTyWj 1 1 4660 1 1280) []).1,
   (lower2T Γwj (eTyWj 1 1 4660 1 1280) []).2.map fun x => S3.needW x.2)

end Brownfield.BTP2

open Brownfield.BTP2 in
#eval (partsWj, partsWj.1 + partsWj.2.1 + partsWj.2.2.foldl (· + ·) 0)

open Brownfield.BTP2 in
#eval needsWj

namespace Brownfield.BTP2
open VIRC VIRL1 VIRL2 Brownfield Brownfield.S2BS Brownfield.S2BX

set_option profiler true in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
/-- S3's first fact: the whole's code bytes are under 2 ^ 40, decided by the kernel on the tree. -/
theorem bytesWj_lt : S3.bytes CWj (S3.allCode CWj (lower2T Γwj (eTyWj 1 1 4660 1 1280) []).2
    (lower2T Γwj (eTyWj 1 1 4660 1 1280) []).1) < 2 ^ 40 := by
  rw [bytes_allCode]
  decide +kernel

end Brownfield.BTP2

#print axioms Brownfield.BTP2.bytesWj_lt
