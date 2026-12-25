/-
  STATUS-vir row 746 (the HARDENED strlcpy witness), a MEASUREMENT before its pin: row 745's X86WitUnjProbe on strlcpy's terms, on
  step 3's machine (src "a" at p0Z, Ls = 2; dst the 16-cell zero region at pbSc, Ld = 16), at dsize = 4. For the hardened term
  (`eTySj 4`) and, as the CONTROL, the plain one (`eTyS 4`, whose witness X86WitSt reads a return at step 114 and 448,338 bytes):
  run₂'s first return step and whether the returned atom evaluates; the buffer need; the byte count and the stub head; the least
  no-RES walk fuel at laySc.
-/
import Brownfield.S2B.X86WitSt
import Brownfield.S2B.X86Svj

namespace Brownfield.SCVJ
open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB Brownfield.WRD Brownfield.S2BX

def isRet (c : Config) : Bool := match c.1 with
  | .ret _ => true
  | _ => false

def evS (c : Config) : String := match c.1 with
  | .ret a => match Atom.eval a with
    | some _ => "eval some"
    | none => "eval none"
  | _ => "not ret"

def cJ : Config := (instL 0 [.const (.cap p0Z), .const (.cap pbSc)] (eTySj 4), σSc ⊎ Store.empty)
def cP : Config := (instL 0 [.const (.cap p0Z), .const (.cap pbSc)] (eTyS 4), σSc ⊎ Store.empty)

def args : List W := [scaleLay p0Z, BitVec.ofNat 64 2, scaleLay pbSc, BitVec.ofNat 64 16]

def s0 (Γ : Ctx S₂) (e : Tm₂) : WSt × WMem := (.run (lower2T Γ e []).1 args [], scaleMem (σSc ⊎ Store.empty))

def CtxOf (Γ : Ctx S₂) (e : Tm₂) : S3.Ctx3 := S3.ctxOfU ilen15 (lower2T Γ e []).2 (lower2T Γ e []).1 base0

def bytesOf (Γ : Ctx S₂) (e : Tm₂) : Nat := S3.bytes (CtxOf Γ e) (S3.allCode (CtxOf Γ e) (lower2T Γ e []).2 (lower2T Γ e []).1)

def needs (Γ : Ctx S₂) (e : Tm₂) : Nat × List Nat := (S3.needW (lower2T Γ e []).1, (lower2T Γ e []).2.map (fun x => S3.needW x.2))

def fuel (Γ : Ctx S₂) (e : Tm₂) : Option Nat := (List.range 3000).find? (fun k => okRun laySc (lower2T Γ e []).2 k (s0 Γ e))

end Brownfield.SCVJ

open Brownfield.SCVJ VIRC VIRL1 VIRL2 in
#eval ((List.range 3000).find? (fun k => isRet (run₂ k cJ)), evS (run₂ 5000 cJ),
  (List.range 3000).find? (fun k => isRet (run₂ k cP)), evS (run₂ 5000 cP))

open Brownfield.SCVJ VIRC VIRL1 VIRL2 Brownfield.S2BS in
#eval (needs Γsj (eTySj 4), needs Γs (eTyS 4))

open Brownfield.SCVJ VIRC VIRL1 VIRL2 Brownfield.S2BS in
#eval (bytesOf Γsj (eTySj 4), bytesOf Γs (eTyS 4),
  S3.bytes (CtxOf Γsj (eTySj 4)) (S3.stubHead (CtxOf Γsj (eTySj 4))), S3.bytes (CtxOf Γs (eTyS 4)) (S3.stubHead (CtxOf Γs (eTyS 4))))

open Brownfield.SCVJ VIRC VIRL1 VIRL2 Brownfield.S2BS in
#eval (fuel Γsj (eTySj 4), fuel Γs (eTyS 4))
