/-
  STATUS-vir row 737, PREDICTIONS-T-MOVEFORM MF6: does the S2-B checker accept T's OWN --movechk-formed term? T's term for the
  fixture probes/movechk_formed/mc_fdiff (`(p + 20) - p`) at the hardened flags (`--layer --no-default --movechk --cap-var
  --poison-join`) + `--movechk-formed` (`tl_mc_fdiff_mf`: one formed-pointer probe) and, as the control, without the flag
  (`tl_mc_fdiff_mc`), each spliced VERBATIM from T's printed file by tools/mk_moveform_probe.py. One cap and a `bits 32` result, so
  TypedKv's Γk and kvTr fit. Each check prints its Bool, so a refusal is a reading, not an error.
-/
import Brownfield.S2B.TypedKv

namespace Brownfield.MF
open VIRC VIRL1 VIRL2 Brownfield.S2BS
open Brownfield.S2BT (retypeT)

def tl_mc_fdiff_mf_body : Code :=
  (.ite (.prim .eq [(.prim .add [(.const (.int 0)), (.const (.int 20))]), (.const (.int 0))]) (.letOp (.m (.ofInt .w64)) [(.prim .sub [(.prim .add [(.const (.int 0)), (.const (.int 20))]), (.const (.int 0))])] (.letOp (.m (.trunc .p32_64)) [(.var 0)] (.ret (.var 0)))) (.letE (.ret (.fst (.snd (.var 0)))) (.letOp .load [(.var 0), (.prim .sub [(.prim .add [(.const (.int 0)), (.const (.int 20))]), (.const (.int 1))])] (.letOp (.m (.ofInt .w64)) [(.prim .sub [(.prim .add [(.const (.int 0)), (.const (.int 20))]), (.const (.int 0))])] (.letOp (.m (.trunc .p32_64)) [(.var 0)] (.ret (.var 0)))))))

def tl_mc_fdiff_mf  : Code :=
  (.app (.code true tl_mc_fdiff_mf_body) (.pair (.const (.int 0)) (.pair (.var 0) (.const (.int 0)))))

def tl_mc_fdiff_mc_body : Code :=
  (.letOp (.m (.ofInt .w64)) [(.prim .sub [(.prim .add [(.const (.int 0)), (.const (.int 20))]), (.const (.int 0))])] (.letOp (.m (.trunc .p32_64)) [(.var 0)] (.ret (.var 0))))

def tl_mc_fdiff_mc  : Code :=
  (.app (.code true tl_mc_fdiff_mc_body) (.pair (.const (.int 0)) (.pair (.var 0) (.const (.int 0)))))

def eMf : Tm₂ := raiseT tl_mc_fdiff_mf
def mfArg : Atom₂ :=
  match eMf with
  | .app _ x => x
  | _ => .const .unit
def mfTa : Ty₂ := (inferA Γk mfArg).getD tunit
def eTyMf : Tm₂ := retypeT (mfTa, kvTr) Γk eMf

def eMc : Tm₂ := raiseT tl_mc_fdiff_mc
def mcArg : Atom₂ :=
  match eMc with
  | .app _ x => x
  | _ => .const .unit
def mcTa : Ty₂ := (inferA Γk mcArg).getD tunit
def eTyMc : Tm₂ := retypeT (mcTa, kvTr) Γk eMc

end Brownfield.MF

open Brownfield.MF Brownfield.S2BS VIRC in
#eval (Tm.wfB 1 eMf, Tm.fnOk eMf, Tm.ok2 eMf, Tm.wfB 0 eMf, checkT Γk [true] eTyMf kvTr)
open Brownfield.MF Brownfield.S2BS VIRC in
#eval (Tm.wfB 1 eMc, Tm.fnOk eMc, Tm.ok2 eMc, Tm.wfB 0 eMc, checkT Γk [true] eTyMc kvTr)
