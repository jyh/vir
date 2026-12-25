/-
  STATUS-vir row 774, a MEASUREMENT before its pin: the concrete sizes of the HARDENED agent-written sudo fix B1's closed x86
  witness at row 744's input (fr = p0Z holds "a" packed as one argument, ua = pbSc the 16-cell zero region, size = 4, k = 1, on
  X86WitSt's machine, layout laySc), each beside the CONTROL, p1's hardened term `eTyUpj 4 1`, whose witness X86WitUnj records
  453,625 code bytes, a run₂ return at 133 and a least no-RES walk fuel of 151: run₂'s first return step and whether the returned
  atom evaluates; the buffer needs against laySc.bufN; the code bytes and the stub head's bytes against laySc.stubRet - base0; the
  least no-RES walk fuel at laySc; the word-run stop index.
-/
import Brownfield.S2B.X86WitUnj
import Brownfield.S2B.TypedBj

namespace Brownfield.B1P
open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB Brownfield.WRD Brownfield.S2BX Brownfield.S2BXJ

def isRet (c : Config) : Bool := match c.1 with
  | .ret _ => true
  | _ => false

def evS (c : Config) : String := match c.1 with
  | .ret a => match Atom.eval a with
    | some _ => "eval some"
    | none => "eval none"
  | _ => "not ret"

def cB : Config := (instL 0 [.const (.cap p0Z), .const (.cap pbSc)] (eTyBj 4 1), σSc ⊎ Store.empty)
def cP : Config := (instL 0 [.const (.cap p0Z), .const (.cap pbSc)] (eTyUpj 4 1), σSc ⊎ Store.empty)

def s0 (Γ : Ctx S₂) (e : Tm₂) : WSt × WMem :=
  (.run (lower2T Γ e []).1 [scaleLay p0Z, BitVec.ofNat 64 2, scaleLay pbSc, BitVec.ofNat 64 16] [], scaleMem (σSc ⊎ Store.empty))

def CtxOf (Γ : Ctx S₂) (e : Tm₂) : S3.Ctx3 := S3.ctxOfU ilen15 (lower2T Γ e []).2 (lower2T Γ e []).1 base0

def bytesOf (Γ : Ctx S₂) (e : Tm₂) : Nat := S3.bytes (CtxOf Γ e) (S3.allCode (CtxOf Γ e) (lower2T Γ e []).2 (lower2T Γ e []).1)

def stubOf (Γ : Ctx S₂) (e : Tm₂) : Nat := S3.bytes (CtxOf Γ e) (S3.stubHead (CtxOf Γ e))

def needs (Γ : Ctx S₂) (e : Tm₂) : Nat × List Nat := (S3.needW (lower2T Γ e []).1, (lower2T Γ e []).2.map (fun x => S3.needW x.2))

def fuel (Γ : Ctx S₂) (e : Tm₂) : Option Nat := (List.range 2001).find? (fun k => okRun laySc (lower2T Γ e []).2 k (s0 Γ e))

def stop (Γ : Ctx S₂) (e : Tm₂) : Option Nat :=
  (List.range 2001).find? (fun j => (stepW (lower2T Γ e []).2 (runWS (lower2T Γ e []).2 j (s0 Γ e))).isNone)

end Brownfield.B1P

open Brownfield.B1P VIRC VIRL1 VIRL2 in
#eval ((List.range 1001).find? (fun k => isRet (run₂ k cB)), evS (run₂ 1000 cB),
  (List.range 1001).find? (fun k => isRet (run₂ k cP)), evS (run₂ 1000 cP))

open Brownfield.B1P VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BX in
#eval (needs Γbj (eTyBj 4 1), needs Γpj (eTyUpj 4 1), laySc.bufN)

open Brownfield.B1P VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BX in
#eval (bytesOf Γbj (eTyBj 4 1), bytesOf Γpj (eTyUpj 4 1), stubOf Γbj (eTyBj 4 1), stubOf Γpj (eTyUpj 4 1),
  laySc.stubRet.toNat - Brownfield.base0.toNat)

open Brownfield.B1P VIRC VIRL1 VIRL2 Brownfield.S2BS in
#eval (fuel Γbj (eTyBj 4 1), fuel Γpj (eTyUpj 4 1))

open Brownfield.B1P VIRC VIRL1 VIRL2 Brownfield.S2BS in
#eval (stop Γbj (eTyBj 4 1), stop Γpj (eTyUpj 4 1))
