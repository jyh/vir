/-
  STATUS-vir row 771 stage 2b, a MEASUREMENT before its pin: the concrete sizes of the HARDENED A1 count's closed witness and main
  side at the name "a" (X86WitZv's p0Z, fnZ, σZ, layZ), each beside the CONTROL, 1.11.0's hardened count (`eTyKj`, whose witness
  X86WitKj and main side X86MainKj read a word-run stop of 123 at fuel 1000 and a run₂ return within NKj = 1000): run₂'s first
  return step and whether the returned atom evaluates; the buffer needs against layZ.bufN; the code bytes and the stub head's
  bytes against layZ.stubRet - base0; the least no-RES walk fuel at layZ; the word-run stop index; the count's value at "a".
-/
import Brownfield.S2B.X86WitZv
import Brownfield.S2B.TypedKj
import Brownfield.S2B.TypedKA1j
import Brownfield.S2B.WRunOk
import Brownfield.GreenCaresRelA1
import Brownfield.GreenCaresCountV

namespace Brownfield.KA1P
open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB Brownfield.WRD Brownfield.S2BX

def isRet (c : Config) : Bool := match c.1 with
  | .ret _ => true
  | _ => false

def evS (c : Config) : String := match c.1 with
  | .ret a => match Atom.eval a with
    | some _ => "eval some"
    | none => "eval none"
  | _ => "not ret"

def cA : Config := (instL 0 [.const (.cap p0Z)] eTyKA1j, σZ ⊎ Store.empty)
def cK : Config := (instL 0 [.const (.cap p0Z)] eTyKj, σZ ⊎ Store.empty)

def s0 (Γ : Ctx S₂) (e : Tm₂) : WSt × WMem :=
  (.run (lower2T Γ e []).1 [scaleLay p0Z, BitVec.ofNat 64 2] [], scaleMem (σZ ⊎ Store.empty))

def CtxOf (Γ : Ctx S₂) (e : Tm₂) : S3.Ctx3 := S3.ctxOfU ilen15 (lower2T Γ e []).2 (lower2T Γ e []).1 base0

def bytesOf (Γ : Ctx S₂) (e : Tm₂) : Nat := S3.bytes (CtxOf Γ e) (S3.allCode (CtxOf Γ e) (lower2T Γ e []).2 (lower2T Γ e []).1)

def stubOf (Γ : Ctx S₂) (e : Tm₂) : Nat := S3.bytes (CtxOf Γ e) (S3.stubHead (CtxOf Γ e))

def needs (Γ : Ctx S₂) (e : Tm₂) : Nat × List Nat := (S3.needW (lower2T Γ e []).1, (lower2T Γ e []).2.map (fun x => S3.needW x.2))

def fuel (Γ : Ctx S₂) (e : Tm₂) : Option Nat := (List.range 1001).find? (fun k => okRun layZ (lower2T Γ e []).2 k (s0 Γ e))

def stop (Γ : Ctx S₂) (e : Tm₂) : Option Nat :=
  (List.range 1001).find? (fun j => (stepW (lower2T Γ e []).2 (runWS (lower2T Γ e []).2 j (s0 Γ e))).isNone)

end Brownfield.KA1P

open Brownfield.KA1P VIRC VIRL1 VIRL2 in
#eval ((List.range 1001).find? (fun k => isRet (run₂ k cA)), evS (run₂ 1000 cA),
  (List.range 1001).find? (fun k => isRet (run₂ k cK)), evS (run₂ 1000 cK))

open Brownfield.KA1P VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BX in
#eval (needs Γka1j eTyKA1j, needs Γkj eTyKj, layZ.bufN)

open Brownfield.KA1P VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BX in
#eval (bytesOf Γka1j eTyKA1j, bytesOf Γkj eTyKj, stubOf Γka1j eTyKA1j, stubOf Γkj eTyKj, layZ.stubRet.toNat - Brownfield.base0.toNat)

open Brownfield.KA1P VIRC VIRL1 VIRL2 Brownfield.S2BS in
#eval (fuel Γka1j eTyKA1j, fuel Γkj eTyKj)

open Brownfield.KA1P VIRC VIRL1 VIRL2 Brownfield.S2BS in
#eval (stop Γka1j eTyKA1j, stop Γkj eTyKj)

open Brownfield.S2BX in
#eval (Brownfield.CRA1.cntA1 p0Z fnZ 1, Brownfield.CK.cntK p0Z fnZ 1)
