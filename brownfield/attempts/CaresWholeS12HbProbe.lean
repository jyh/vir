/-
  STATUS-vir row 801 stage S12, a MEASUREMENT before its pin (declared probe; not a proof of anything): the ELABORATION heartbeats
  of the template forms (TypedAvj, StaticsAvj, TransferAvj, StaticsFj) re-aimed at the whole of c-ares ares_create_query's
  hardened term (323,692 B of TL, 5.7x adler's), each under `#count_heartbeats in`. The parameterised goals are the
  template's `rfl` (the elaborator evaluates them); the closed Bool goals are `decide +kernel` (the kernel alone, as
  CaresWholeWjProbe). Question: which template declarations stay under maxHeartbeats 200000 at this size.
-/
import Brownfield.S2B.TypedS
import Brownfield.S2B.ComposeT
import Brownfield.GreenCaresWholeJTop
import VIRC.Fragment2
import VIRC.Lower2
import VIRC.S1
import Mathlib.Util.CountHeartbeats

-- each proof inside its counted command (without this, `#count_heartbeats in` reads the header only: bf-283)
set_option Elab.async false

-- ⛔ A MEASUREMENT ONLY, UNSOUND BY DESIGN: the kernel does not check these, so each reading is the elaboration alone (what
-- maxHeartbeats bounds). Nothing here is a proof of anything.
set_option debug.skipKernelTC true

namespace Brownfield.S2BS.HBW
open VIRC VIRL1 VIRL2
open Brownfield.S2BT (retypeT)

def Γwj : Ctx S₂ := [tcap, tcap, tcap, tcap]

def wjArg : Atom₂ :=
  match WJ.eWj 0 0 0 0 0 with
  | .letOp _ _ _ (.letOp _ _ _ (.letOp _ _ _ (.letOp _ _ _ (.letOp _ _ _ (.app _ x))))) => x
  | _ => .const .unit

def wjTa : Ty₂ :=
  (inferA (.base (.bits .w32) :: .base (.bits .w32) :: .base (.bits .w16) :: .base (.bits .w32) :: .base (.bits .w32) :: Γwj)
    wjArg).getD tunit
def wjTr : Ty₂ := .base (.bits .w32)

def eTyWj (dnsclass type id rd max_udp_size : Int) : Tm₂ := retypeT (wjTa, wjTr) Γwj (WJ.eWj dnsclass type id rd max_udp_size)

def wjBody : Tm₂ :=
  match eTyWj 0 0 0 0 0 with
  | .letOp _ _ _ (.letOp _ _ _ (.letOp _ _ _ (.letOp _ _ _ (.letOp _ _ _ b)))) => b
  | _ => .ret (.const .unit)

#count_heartbeats in
set_option maxRecDepth 200000 in
theorem p01_lift (d t i r m : Int) : lowerT (eTyWj d t i r m) = tl_cares_whole_mcvj d t i r m := rfl

#count_heartbeats in
set_option maxRecDepth 200000 in
theorem p02_check (d t i r m : Int) : checkT Γwj [true, true, true, true] (eTyWj d t i r m) wjTr = true := by rfl

#count_heartbeats in
set_option maxRecDepth 200000 in
theorem p03_untyped : checkT Γwj [true, true, true, true] (WJ.eWj 0 0 0 0 0) wjTr = false := by decide +kernel

#count_heartbeats in
set_option maxRecDepth 200000 in
theorem p04_nostore : S2BT.checkT Γwj [true, true, true, true] (eTyWj 0 0 0 0 0) wjTr = false := by decide +kernel

#count_heartbeats in
set_option maxRecDepth 200000 in
theorem p05_wfB (d t i r m : Int) : Tm.wfB 4 (eTyWj d t i r m) = true := rfl

#count_heartbeats in
set_option maxRecDepth 200000 in
theorem p06_fnOk (d t i r m : Int) : Tm.fnOk (eTyWj d t i r m) = true := rfl

#count_heartbeats in
set_option maxRecDepth 200000 in
theorem p07_body_ok2 : Tm.ok2 wjBody = true := by decide +kernel

#count_heartbeats in
set_option maxRecDepth 200000 in
theorem p08_ok2 (d t i r m : Int) (h1 : inRange d = true) (h2 : inRange t = true) (h3 : inRange i = true)
    (h4 : inRange r = true) (h5 : inRange m = true) : Tm.ok2 (eTyWj d t i r m) = true := by
  show ((inRange d && true) && ((inRange t && true) && ((inRange i && true) && ((inRange r && true) &&
    ((inRange m && true) && Tm.ok2 wjBody))))) = true
  rw [h1, h2, h3, h4, h5, p07_body_ok2]; rfl

#count_heartbeats in
set_option maxRecDepth 200000 in
theorem p09_hT_len (d t i r m : Int) :
    (lower2T Γwj (eTyWj d t i r m) []).2.length = (lower2T Γwj (eTyWj 0 0 0 0 0) []).2.length := rfl

#count_heartbeats in
set_option maxRecDepth 200000 in
theorem p10_hT0 : (lower2T Γwj (eTyWj 0 0 0 0 0) []).2.length < 2 ^ 64 := by decide +kernel

#count_heartbeats in
set_option maxRecDepth 200000 in
theorem p11_link (d t i r m name call bufp buflenp : Int) :
    raiseT (lowerT (instL 0 [.const (.cap call), .const (.cap buflenp), .const (.cap bufp), .const (.cap name)]
      (eTyWj d t i r m))) = WJ.eWj' d t i r m name call bufp buflenp := rfl

#count_heartbeats in
set_option maxRecDepth 200000 in
theorem p12_lowerT_link (d t i r m name call bufp buflenp : Int) :
    lowerT (instL 0 [.const (.cap call), .const (.cap buflenp), .const (.cap bufp), .const (.cap name)] (eTyWj d t i r m)) =
      lowerT (WJ.eWj' d t i r m name call bufp buflenp) := rfl

#count_heartbeats in
set_option maxRecDepth 200000 in
theorem p13_frag_typed (d t i r m name call bufp buflenp : Int) :
    Fragment.ok (instL 0 [.const (.cap call), .const (.cap buflenp), .const (.cap bufp), .const (.cap name)]
      (eTyWj d t i r m)) = true := rfl

#count_heartbeats in
set_option maxRecDepth 200000 in
theorem p14_frag_eWj' (d t i r m name call bufp buflenp : Int) :
    Fragment.ok (WJ.eWj' d t i r m name call bufp buflenp) = true := rfl

end Brownfield.S2BS.HBW
