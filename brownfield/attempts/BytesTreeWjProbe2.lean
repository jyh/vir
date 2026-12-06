/-
  STATUS-vir row 805 METHOD S, probe 2b (declared; NOT of record), after bf-844: there the INTERPRETER aborted (deep recursion,
  1,290,378 frames) building `CWj` for an `#eval`, because compiled code evaluates `ctxOfB`'s body addresses (the flat byte sum)
  strictly; the kernel theorem was never reached. Here (a) the `#eval`s size with bf-768's sizing context `C0of` (ctxOfB's C0
  field for field: no body addresses; `gsz` reads only ilen, chk, tblLen and fix, which C0 and the real context share), and
  (b) the kernel decides the bytes < 2 ^ 40 at the REAL context `CWj` (lazy: no field holding an address is projected).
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

/-- bf-768's sizing context: ctxOfB's C0 field for field at ilen15, unchecked. -/
def C0of (tbl : Table) : S3.Ctx3 :=
  { ilen := ilen15, chk := false, fault := 0, ovf := 0, res := 0, body := fun _ => 0,
    fix := fun i => (tbl[i]?.map (·.1)).getD false, tblLen := tbl.length }

def tblWj : Table := (lower2T Γwj (eTyWj 1 1 4660 1 1280) []).2
def mainWj : WCode := (lower2T Γwj (eTyWj 1 1 4660 1 1280) []).1

/-- The closed form's three parts at the sizing context. -/
def partsWj : Nat × Nat × List Nat :=
  (S3.bytes (C0of tblWj) (S3.entryStub (S3.mainAddr (C0of tblWj)) ++ S3.exitCode S3.stFault ++ S3.exitCode S3.stOvf ++
     S3.exitCode S3.stRes),
   S3.gsz (C0of tblWj) mainWj,
   (tblWj.zipIdx.map fun p => S3.gsz (C0of tblWj) p.1.2))

/-- main's buffer need and each table body's. -/
def needsWj : Nat × List Nat := (S3.needW mainWj, tblWj.map fun x => S3.needW x.2)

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
/-- S3's first fact: the whole's code bytes are under 2 ^ 40, decided by the kernel on the tree at the real context. -/
theorem bytesWj_lt : S3.bytes CWj (S3.allCode CWj (lower2T Γwj (eTyWj 1 1 4660 1 1280) []).2
    (lower2T Γwj (eTyWj 1 1 4660 1 1280) []).1) < 2 ^ 40 := by
  rw [bytes_allCode]
  decide +kernel

end Brownfield.BTP2

#print axioms Brownfield.BTP2.bytesWj_lt
