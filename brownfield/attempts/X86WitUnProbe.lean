/-
  STATUS-vir row 744 step 4, a MEASUREMENT before its pin (no object yet): sudo's unescape family on step 3's strlcpy machine
  (fr = "a" packed as one argument at p0Z, Lf = 2; ua = the 16-cell zero region at pbSc, Lu = 16), at size = 4, k = 1,
  zs = [1]. For each of the three terms (p2 `eTyU 4 1`, p1 `eTyUp 4 1`, m2 `eTyM 4`): run₂'s first return step and whether the
  returned atom evaluates; the buffer need; the byte count; the least no-RES walk fuel at laySc. Then the family's source
  facts by `decide` (a failure is a reading).
-/
import Brownfield.S2B.X86WitSt
import Brownfield.S2B.Item5X86Up
import Brownfield.S2B.X86Mv
import Brownfield.S2B.X86MvV

namespace Brownfield.SCU
open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BE Brownfield.LoaderB Brownfield.WRD Brownfield.S2BX

def isRet (c : Config) : Bool := match c.1 with
  | .ret _ => true
  | _ => false

def evS (c : Config) : String := match c.1 with
  | .ret a => match Atom.eval a with
    | some _ => "eval some"
    | none => "eval none"
  | _ => "not ret"

def cU : Config := (instL 0 [.const (.cap p0Z), .const (.cap pbSc)] (eTyU 4 1), σSc ⊎ Store.empty)
def cUp : Config := (instL 0 [.const (.cap p0Z), .const (.cap pbSc)] (eTyUp 4 1), σSc ⊎ Store.empty)
def cM : Config := (instL 0 [.const (.cap p0Z), .const (.cap pbSc)] (eTyM 4), σSc ⊎ Store.empty)

def args : List W := [scaleLay p0Z, BitVec.ofNat 64 2, scaleLay pbSc, BitVec.ofNat 64 16]

def s0 (Γ : Ctx S₂) (e : Tm₂) : WSt × WMem := (.run (lower2T Γ e []).1 args [], scaleMem (σSc ⊎ Store.empty))

def CtxOf (Γ : Ctx S₂) (e : Tm₂) : S3.Ctx3 := S3.ctxOfU ilen15 (lower2T Γ e []).2 (lower2T Γ e []).1 base0

def bytesOf (Γ : Ctx S₂) (e : Tm₂) : Nat := S3.bytes (CtxOf Γ e) (S3.allCode (CtxOf Γ e) (lower2T Γ e []).2 (lower2T Γ e []).1)

def needs (Γ : Ctx S₂) (e : Tm₂) : Nat × List Nat := (S3.needW (lower2T Γ e []).1, (lower2T Γ e []).2.map (fun x => S3.needW x.2))

def fuel (Γ : Ctx S₂) (e : Tm₂) : Option Nat := (List.range 3000).find? (fun k => okRun laySc (lower2T Γ e []).2 k (s0 Γ e))

end Brownfield.SCU

open Brownfield.SCU VIRC VIRL1 VIRL2 in
#eval ((List.range 3000).find? (fun k => isRet (run₂ k cU)), evS (run₂ 5000 cU),
  (List.range 3000).find? (fun k => isRet (run₂ k cUp)), evS (run₂ 5000 cUp),
  (List.range 3000).find? (fun k => isRet (run₂ k cM)), evS (run₂ 5000 cM))

open Brownfield.SCU VIRC VIRL1 VIRL2 Brownfield.S2BS in
#eval (needs Γu (eTyU 4 1), needs Γp (eTyUp 4 1), needs Γm (eTyM 4))

open Brownfield.SCU VIRC VIRL1 VIRL2 Brownfield.S2BS in
#eval (bytesOf Γu (eTyU 4 1), bytesOf Γp (eTyUp 4 1), bytesOf Γm (eTyM 4),
  S3.bytes (CtxOf Γu (eTyU 4 1)) (S3.stubHead (CtxOf Γu (eTyU 4 1))))

open Brownfield.SCU VIRC VIRL1 VIRL2 Brownfield.S2BS in
#eval (fuel Γu (eTyU 4 1), fuel Γp (eTyUp 4 1), fuel Γm (eTyM 4))

open Brownfield.SCU VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BX in
#eval ((joinS p0Z fnZ 0 [1]).length, (allU p0Z fnZ 1).length)

open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BX in
theorem tSeg : Seg p0Z 2 fnZ 0 [1] := by decide

open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BX in
theorem tNoBug : NoBug p0Z fnZ 0 [1] := by decide

open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BX in
theorem tSD : (joinS p0Z fnZ 0 [1]).length ≤ (BitVec.ofInt 64 4).toNat := by decide

open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BX in
theorem tU : ((allU p0Z fnZ 1).length : Int) + 1 ≤ ((16 : Nat) : Int) := by decide
