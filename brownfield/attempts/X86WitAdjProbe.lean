/-
  STATUS-vir row 748 (the HARDENED adler32_z witness), a MEASUREMENT before its pin: row 746's X86WitSvjProbe on adler's terms, on
  X86WitAd's machine ("a" at p0Z, L = 2, X86WitZv's σZ), at adler = 1, len = 2. For the hardened term (`eTyAj 1 2`) and, as the
  CONTROL, the plain one (`eTyA 1 2`, whose witness X86WitAd reads 849,711 bytes and walks at fuel 2000 with NAd = 1000): run₂'s
  first return step and whether the returned atom evaluates; the buffer need; the byte count and the stub head; the least no-RES
  walk fuel at layZ.
-/
import Brownfield.S2B.X86WitAd
import Brownfield.S2B.X86Avj

namespace Brownfield.SCAJ
open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB Brownfield.WRD Brownfield.S2BX

def isRet (c : Config) : Bool := match c.1 with
  | .ret _ => true
  | _ => false

def evS (c : Config) : String := match c.1 with
  | .ret a => match Atom.eval a with
    | some _ => "eval some"
    | none => "eval none"
  | _ => "not ret"

def cJ : Config := (instL 0 [.const (.cap p0Z)] (eTyAj 1 ((2 : Nat) : Int)), σZ ⊎ Store.empty)
def cP : Config := (instL 0 [.const (.cap p0Z)] (eTyA 1 ((2 : Nat) : Int)), σZ ⊎ Store.empty)

def args : List W := [scaleLay p0Z, BitVec.ofNat 64 2]

def s0 (Γ : Ctx S₂) (e : Tm₂) : WSt × WMem := (.run (lower2T Γ e []).1 args [], scaleMem (σZ ⊎ Store.empty))

def CtxOf (Γ : Ctx S₂) (e : Tm₂) : S3.Ctx3 := S3.ctxOfU ilen15 (lower2T Γ e []).2 (lower2T Γ e []).1 base0

def bytesOf (Γ : Ctx S₂) (e : Tm₂) : Nat := S3.bytes (CtxOf Γ e) (S3.allCode (CtxOf Γ e) (lower2T Γ e []).2 (lower2T Γ e []).1)

def needs (Γ : Ctx S₂) (e : Tm₂) : Nat × List Nat := (S3.needW (lower2T Γ e []).1, (lower2T Γ e []).2.map (fun x => S3.needW x.2))

def fuel (Γ : Ctx S₂) (e : Tm₂) : Option Nat := (List.range 3000).find? (fun k => okRun layZ (lower2T Γ e []).2 k (s0 Γ e))

end Brownfield.SCAJ

open Brownfield.SCAJ VIRC VIRL1 VIRL2 in
#eval ((List.range 3000).find? (fun k => isRet (run₂ k cJ)), evS (run₂ 1000 cJ),
  (List.range 3000).find? (fun k => isRet (run₂ k cP)), evS (run₂ 1000 cP))

open Brownfield.SCAJ VIRC VIRL1 VIRL2 Brownfield.S2BS in
#eval (needs Γaj (eTyAj 1 ((2 : Nat) : Int)), needs Γa (eTyA 1 ((2 : Nat) : Int)), layZ.bufN)

open Brownfield.SCAJ VIRC VIRL1 VIRL2 Brownfield.S2BS in
#eval (bytesOf Γaj (eTyAj 1 ((2 : Nat) : Int)), bytesOf Γa (eTyA 1 ((2 : Nat) : Int)),
  S3.bytes (CtxOf Γaj (eTyAj 1 ((2 : Nat) : Int))) (S3.stubHead (CtxOf Γaj (eTyAj 1 ((2 : Nat) : Int)))),
  S3.bytes (CtxOf Γa (eTyA 1 ((2 : Nat) : Int))) (S3.stubHead (CtxOf Γa (eTyA 1 ((2 : Nat) : Int)))))

open Brownfield.SCAJ VIRC VIRL1 VIRL2 Brownfield.S2BS in
#eval (fuel Γaj (eTyAj 1 ((2 : Nat) : Int)), fuel Γa (eTyA 1 ((2 : Nat) : Int)))
