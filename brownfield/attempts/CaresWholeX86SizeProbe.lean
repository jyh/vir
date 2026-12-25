/-
  STATUS-vir row 799 (PREDICTIONS-CARES-WHOLE-X86-SIZE), a MEASUREMENT before any x86 stage of the whole of c-ares
  ares_create_query (the hardened term, CaresWholeWjProbe's `eWj`), at the 0a instance (dnsclass 1, type 1, id 4660, rd 1,
  max_udp_size 1280), beside the CONTROL, hardened adler (`eTyAj 1 2`, whose witness X86WitAdj records 973,681 bytes):
  - the typed lift, TypedAvj's form: Γ₀ the four caps, the fix's argument type by `inferA` under the five `ofInt` binds
    (dnsclass w32, type w32, id w16, rd w32, max_udp_size w32; the last bound is index 0), the result `bits 32`;
  - the checker's verdict on it, by EVALUATION (`#eval`, not the kernel), and on the `tunit` lift (the control: false);
  - the compiled code's size at ilen15 and base0 (X86WitAdjProbe's `bytesOf`), the stub head, and the word-program needs.
  Nothing here is a theorem; the file is a probe.
-/
import Brownfield.S2B.X86WitAd
import Brownfield.S2B.X86Avj
import Brownfield.CaresWholeWjProbe

namespace Brownfield.SCWX
open VIRC VIRL1 VIRL2 Brownfield.S2BS
open Brownfield.S2BT (retypeT)

/-- Γ₀ (T's `--cap-var` header): `[CAP_call, CAP_buflenp, CAP_bufp, CAP_name]`, four caps. -/
def Γwh : Ctx S₂ := [tcap, tcap, tcap, tcap]

/-- The fix's argument tuple, under the five `ofInt` binds. -/
def whArg : Atom₂ :=
  match WJ.eWj 0 0 0 0 0 with
  | .letOp _ _ _ (.letOp _ _ _ (.letOp _ _ _ (.letOp _ _ _ (.letOp _ _ _ (.app _ x))))) => x
  | _ => .const .unit

def whTa : Ty₂ :=
  (inferA (.base (.bits .w32) :: .base (.bits .w32) :: .base (.bits .w16) :: .base (.bits .w32) :: .base (.bits .w32) :: Γwh)
    whArg).getD tunit
def whTr : Ty₂ := .base (.bits .w32)

def eTyWh (dnsclass type id rd max_udp_size : Int) : Tm₂ := retypeT (whTa, whTr) Γwh (WJ.eWj dnsclass type id rd max_udp_size)

def CtxOf (Γ : Ctx S₂) (e : Tm₂) : S3.Ctx3 := S3.ctxOfU ilen15 (lower2T Γ e []).2 (lower2T Γ e []).1 base0

def bytesOf (Γ : Ctx S₂) (e : Tm₂) : Nat := S3.bytes (CtxOf Γ e) (S3.allCode (CtxOf Γ e) (lower2T Γ e []).2 (lower2T Γ e []).1)

def stubOf (Γ : Ctx S₂) (e : Tm₂) : Nat := S3.bytes (CtxOf Γ e) (S3.stubHead (CtxOf Γ e))

def needs (Γ : Ctx S₂) (e : Tm₂) : Nat × List Nat := (S3.needW (lower2T Γ e []).1, (lower2T Γ e []).2.map (fun x => S3.needW x.2))

end Brownfield.SCWX

open Brownfield.SCWX VIRC VIRL1 VIRL2 Brownfield.S2BS in
#eval (whTa == tunit, checkT Γwh [true, true, true, true] (eTyWh 1 1 4660 1 1280) whTr,
  checkT Γwh [true, true, true, true] (Brownfield.WJ.eWj 1 1 4660 1 1280) whTr)

open Brownfield.SCWX VIRC VIRL1 VIRL2 Brownfield.S2BS in
#eval (bytesOf Γaj (eTyAj 1 ((2 : Nat) : Int)), bytesOf Γwh (eTyWh 1 1 4660 1 1280))

open Brownfield.SCWX VIRC VIRL1 VIRL2 Brownfield.S2BS in
#eval (stubOf Γaj (eTyAj 1 ((2 : Nat) : Int)), stubOf Γwh (eTyWh 1 1 4660 1 1280),
  (lower2T Γaj (eTyAj 1 ((2 : Nat) : Int)) []).2.length, (lower2T Γwh (eTyWh 1 1 4660 1 1280) []).2.length)

open Brownfield.SCWX VIRC VIRL1 VIRL2 Brownfield.S2BS in
#eval (needs Γaj (eTyAj 1 ((2 : Nat) : Int)), needs Γwh (eTyWh 1 1 4660 1 1280))
