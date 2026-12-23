/-
  STATUS-vir row 744 step 2, a MEASUREMENT before its pin (no object yet): (i) the CHECKED lowering of sum_copy's eTyF 2
  (`S3.ctxOf`/`S3.lower3`, what `S3.B.compile_x86` takes): its byte count and its stub's byte count beside the unchecked
  one's; (ii) the source runs the u32_add/land family's four closed applications need: `run₂`'s first return step and value
  for (eL 1 1, ∅) and (eU 5, ∅). Each #eval prints a reading.
-/
import Brownfield.S2B.X86WitSf
import Brownfield.X86Land11
import Brownfield.X86LandAll
import Brownfield.X86Concrete

namespace Brownfield.SCR
open VIRC VIRL1 VIRL2 Brownfield.S2BS

def isRet (c : Config) : Bool := match c.1 with
  | .ret _ => true
  | _ => false

def valS (c : Config) : String := match c.1 with
  | .ret a => match Atom.eval a with
    | some (.const (.bits _ v)) => s!"bits {v.toNat}"
    | some _ => "eval: not bits"
    | none => "eval: none"
  | _ => "not ret"

def Ck : S3.Ctx3 := S3.ctxOf ilen15 (lower2T Γf (eTyF 2) []).2 (lower2T Γf (eTyF 2) []).1 base0
def Cu' : S3.Ctx3 := S3.ctxOfU ilen15 (lower2T Γf (eTyF 2) []).2 (lower2T Γf (eTyF 2) []).1 base0

end Brownfield.SCR

open Brownfield.SCR Brownfield VIRC VIRL1 VIRL2 Brownfield.S2BS in
#eval (S3.bytes Ck (S3.allCode Ck (lower2T Γf (eTyF 2) []).2 (lower2T Γf (eTyF 2) []).1),
  S3.bytes Cu' (S3.allCode Cu' (lower2T Γf (eTyF 2) []).2 (lower2T Γf (eTyF 2) []).1),
  S3.bytes Ck (S3.stubHead Ck), S3.bytes Cu' (S3.stubHead Cu'))

open Brownfield.SCR Brownfield VIRC VIRL1 VIRL2 in
#eval ((List.range 400).find? (fun k => isRet (run₂ k (eL 1 1, Store.empty))), valS (run₂ 1000 (eL 1 1, Store.empty)),
  (List.range 400).find? (fun k => isRet (run₂ k (eU 5, Store.empty))), valS (run₂ 1000 (eU 5, Store.empty)))
