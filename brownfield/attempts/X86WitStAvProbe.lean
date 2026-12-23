/-
  STATUS-vir row 744 step 3, a MEASUREMENT before its pin (no object yet). (i) strlcpy's eTyS 4 on step 1's store σSc (src "a"
  at p0Z, L = 1; dst the 16-cell zero region at pbSc), Γ₀ = [cap p0Z, cap pbSc]: run₂'s first return step and value; the
  buffer need; the no-RES walk at laySc from the start state with the arguments [scaleLay p0Z, 2, scaleLay pbSc, 16] (least
  fuel); the byte count. (ii) adler32_z's eTyA 1 2 on row 725's σZ (buf "a", L = 2), Γ₀ = [cap p0Z]: the same readings at layZ
  with the arguments [scaleLay p0Z, 2]. Each #eval prints a reading.
-/
import Brownfield.S2B.X86WitSf
import Brownfield.S2B.X86Sv
import Brownfield.S2B.X86Av

namespace Brownfield.SCS
open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB Brownfield.WRD Brownfield.S2BX

def isRet (c : Config) : Bool := match c.1 with
  | .ret _ => true
  | _ => false

def valS (c : Config) : String := match c.1 with
  | .ret a => match Atom.eval a with
    | some (.const (.bits _ v)) => s!"bits {v.toNat}"
    | some _ => "eval: not bits"
    | none => "eval: none"
  | _ => "not ret"

def cS : Config := (instL 0 [.const (.cap p0Z), .const (.cap pbSc)] (eTyS 4), σSc ⊎ Store.empty)
def cA : Config := (instL 0 [.const (.cap p0Z)] (eTyA 1 ((2 : Nat) : Int)), σZ ⊎ Store.empty)

def s0S : WSt × WMem := (.run (lower2T Γs (eTyS 4) []).1
  [scaleLay p0Z, BitVec.ofNat 64 2, scaleLay pbSc, BitVec.ofNat 64 16] [], scaleMem (σSc ⊎ Store.empty))
def s0A : WSt × WMem := (.run (lower2T Γa (eTyA 1 ((2 : Nat) : Int)) []).1
  [scaleLay p0Z, BitVec.ofNat 64 2] [], scaleMem (σZ ⊎ Store.empty))

def CS' : S3.Ctx3 := S3.ctxOfU ilen15 (lower2T Γs (eTyS 4) []).2 (lower2T Γs (eTyS 4) []).1 base0
def CA' : S3.Ctx3 := S3.ctxOfU ilen15 (lower2T Γa (eTyA 1 ((2 : Nat) : Int)) []).2
  (lower2T Γa (eTyA 1 ((2 : Nat) : Int)) []).1 base0

end Brownfield.SCS

open Brownfield.SCS VIRC VIRL1 VIRL2 in
#eval ((List.range 2000).find? (fun k => isRet (run₂ k cS)), valS (run₂ 5000 cS),
  (List.range 2000).find? (fun k => isRet (run₂ k cA)), valS (run₂ 5000 cA))

open Brownfield.SCS VIRC VIRL1 VIRL2 Brownfield.S2BS in
#eval (S3.needW (lower2T Γs (eTyS 4) []).1, (lower2T Γs (eTyS 4) []).2.map (fun x => S3.needW x.2),
  S3.needW (lower2T Γa (eTyA 1 ((2 : Nat) : Int)) []).1,
  (lower2T Γa (eTyA 1 ((2 : Nat) : Int)) []).2.map (fun x => S3.needW x.2))

open Brownfield.SCS VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.WRD Brownfield.S2BX in
#eval ((List.range 3000).find? (fun k => okRun laySc (lower2T Γs (eTyS 4) []).2 k s0S),
  (List.range 3000).find? (fun k => okRun layZ (lower2T Γa (eTyA 1 ((2 : Nat) : Int)) []).2 k s0A))

open Brownfield.SCS VIRC VIRL1 VIRL2 Brownfield.S2BS in
#eval (S3.bytes CS' (S3.allCode CS' (lower2T Γs (eTyS 4) []).2 (lower2T Γs (eTyS 4) []).1), S3.bytes CS' (S3.stubHead CS'),
  S3.bytes CA' (S3.allCode CA' (lower2T Γa (eTyA 1 ((2 : Nat) : Int)) []).2 (lower2T Γa (eTyA 1 ((2 : Nat) : Int)) []).1),
  S3.bytes CA' (S3.stubHead CA'))
