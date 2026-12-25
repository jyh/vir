/-
  STATUS-vir row 750 (the HARDENED crc32_z witness), a MEASUREMENT before its pin: row 748's X86WitAdjProbe on crc32's terms, on
  X86WitCr's machine ("a" at p0Z, Lb = 2, and the 256-cell CRC table at gTCr), at crc = 0, len = 2. For the hardened term
  (`eTyj 0 2`) and, as the CONTROL, the plain one (`eTy 0 2`, whose witness X86WitCr reads 241,175 bytes, returns at step 122 and
  walks at fuel 2000 with NCr = 1000): run₂'s first return step and whether the returned atom evaluates; the buffer needs at
  layCr; the byte count and the stub head; the least no-RES walk fuel at layCr. And the table premise: the hardened claim's
  `hinit` names TL_crc32_cvj's own table, so whether X86WitCr's `hinitCr` (stated over the plain's) is accepted there.
-/
import Brownfield.S2B.X86WitCr
import Brownfield.S2B.X86Cvj

namespace Brownfield.SCCJ
open VIRC VIRL1 VIRL2 Brownfield.S2BT Brownfield.S2BE Brownfield.LoaderB Brownfield.WRD Brownfield.S2BX

def isRet (c : Config) : Bool := match c.1 with
  | .ret _ => true
  | _ => false

def evS (c : Config) : String := match c.1 with
  | .ret a => match Atom.eval a with
    | some _ => "eval some"
    | none => "eval none"
  | _ => "not ret"

def cJ : Config := (instL 0 [.const (.cap gTCr), .const (.cap p0Z)] (eTyj 0 2), σCr ⊎ Store.empty)
def cP : Config := (instL 0 [.const (.cap gTCr), .const (.cap p0Z)] (eTy 0 2), σCr ⊎ Store.empty)

def args : List W := [scaleLay gTCr, BitVec.ofNat 64 256, scaleLay p0Z, BitVec.ofNat 64 2]

def s0 (Γ : Ctx S₂) (e : Tm₂) : WSt × WMem := (.run (lower2T Γ e []).1 args [], scaleMem (σCr ⊎ Store.empty))

def CtxOf (Γ : Ctx S₂) (e : Tm₂) : S3.Ctx3 := S3.ctxOfU ilen15 (lower2T Γ e []).2 (lower2T Γ e []).1 base0

def bytesOf (Γ : Ctx S₂) (e : Tm₂) : Nat := S3.bytes (CtxOf Γ e) (S3.allCode (CtxOf Γ e) (lower2T Γ e []).2 (lower2T Γ e []).1)

def needs (Γ : Ctx S₂) (e : Tm₂) : Nat × List Nat := (S3.needW (lower2T Γ e []).1, (lower2T Γ e []).2.map (fun x => S3.needW x.2))

def fuel (Γ : Ctx S₂) (e : Tm₂) : Option Nat := (List.range 3000).find? (fun k => okRun layCr (lower2T Γ e []).2 k (s0 Γ e))

/-- The table premise at the hardened claim's own table name, by X86WitCr's fact over the plain's. -/
example : ∀ j : Nat, j < 256 → fgCr (gTCr + j) = tl_crc32_cvj_crc_table_init.getD j 0 := hinitCr

set_option maxRecDepth 200000 in
example : tl_crc32_cvj_crc_table_init = tl_crc32_cv_crc_table_init := rfl

end Brownfield.SCCJ

open Brownfield.SCCJ VIRC VIRL1 VIRL2 Brownfield.S2BT Brownfield.S2BX in
#eval ((List.range 3000).find? (fun k => isRet (run₂ k cJ)), evS (run₂ 1000 cJ),
  (List.range 3000).find? (fun k => isRet (run₂ k cP)), evS (run₂ 1000 cP))

open Brownfield.SCCJ VIRC VIRL1 VIRL2 Brownfield.S2BT Brownfield.S2BX in
#eval (needs Γcj (eTyj 0 2), needs Γc (eTy 0 2), layCr.bufN)

open Brownfield.SCCJ VIRC VIRL1 VIRL2 Brownfield.S2BT Brownfield.S2BX in
#eval (bytesOf Γcj (eTyj 0 2), bytesOf Γc (eTy 0 2),
  S3.bytes (CtxOf Γcj (eTyj 0 2)) (S3.stubHead (CtxOf Γcj (eTyj 0 2))),
  S3.bytes (CtxOf Γc (eTy 0 2)) (S3.stubHead (CtxOf Γc (eTy 0 2))))

open Brownfield.SCCJ VIRC VIRL1 VIRL2 Brownfield.S2BT Brownfield.S2BX in
#eval (fuel Γcj (eTyj 0 2), fuel Γc (eTy 0 2))
