/-
  STATUS-vir row 730 A2, a PRICE INPUT (PRICE-T-TRUST ADDENDUM 1): does the Lean chain accept a HARDENED term? T's term for
  c-ares 1.12.0's cares_size_fixed with `--poison` added to row 722's flags (`--layer --no-default --movechk --cap-var --poison`),
  spliced VERBATIM from T's printed file by script (the two defs; T's own header and namespace dropped). The checks are row 722's:
  CaresSizeCvProbe's `Tm.wfB 1`, `Tm.fnOk`, `Tm.ok2`, and TypedZv's `retypeT` + `checkT` decision. Each check prints its Bool, so a
  refusal is a reading, not an error; the plain term's results are printed beside them as the control.
-/
import Brownfield.S2B.TypedZv

namespace Brownfield.HZ
open VIRC VIRL1 VIRL2 Brownfield.S2BS
open Brownfield.S2BT (retypeT)

def tl_cares_size_fixed_mcvp_body : Code :=
  (.ite (.prim .eq [(.fst (.var 0)), (.const (.int 0))]) (.app (.var 1) (.pair (.const (.int 1)) (.pair (.const (.bits .w64 (BitVec.ofNat Width.w64.n 0))) (.pair (.fst (.snd (.snd (.var 0)))) (.const (.int 0)))))) (.ite (.prim .eq [(.fst (.var 0)), (.const (.int 1))]) (.letOp (.m (.toIntS .w64)) [(.fst (.snd (.var 0)))] (.letE (.ret (.fst (.snd (.snd (.var 1))))) (.letOp .load [(.var 0), (.prim .add [(.const (.int 0)), (.var 1)])] (.ite (.prim .and [(.prim .le [(.const (.int 0)), (.var 0)]), (.prim .le [(.var 0), (.const (.int 255))])]) (.letOp (.m (.ofInt .w8)) [(.var 0)] (.letOp (.m (.cmp .eq .w8)) [(.var 0), (.const (.bits .w8 (BitVec.ofNat Width.w8.n 0)))] (.ite (.prim .not [(.var 0)]) (.app (.var 6) (.pair (.const (.int 2)) (.pair (.fst (.snd (.var 5))) (.pair (.fst (.snd (.snd (.var 5)))) (.const (.int 0)))))) (.app (.var 6) (.pair (.const (.int 3)) (.pair (.fst (.snd (.var 5))) (.pair (.fst (.snd (.snd (.var 5)))) (.const (.int 0))))))))) (.app (.const (.int 0)) (.const (.int 0))))))) (.ite (.prim .eq [(.fst (.var 0)), (.const (.int 2))]) (.letOp (.m (.bin .add .w64)) [(.fst (.snd (.var 0))), (.const (.bits .w64 (BitVec.ofNat Width.w64.n 1)))] (.app (.var 2) (.pair (.const (.int 1)) (.pair (.var 0) (.pair (.fst (.snd (.snd (.var 1)))) (.const (.int 0))))))) (.letOp (.m (.bin .add .w64)) [(.fst (.snd (.var 0))), (.const (.bits .w64 (BitVec.ofNat Width.w64.n 2)))] (.ret (.var 0))))))

def tl_cares_size_fixed_mcvp  : Code :=
  (.app (.code true tl_cares_size_fixed_mcvp_body) (.pair (.const (.int 0)) (.pair (.const (.bits .w64 (BitVec.ofNat Width.w64.n 0))) (.pair (.var 0) (.const (.int 0))))))

def eZp : Tm₂ := raiseT tl_cares_size_fixed_mcvp

def zpArg : Atom₂ :=
  match eZp with
  | .app _ x => x
  | _ => .const .unit

def zpTa : Ty₂ := (inferA Γz zpArg).getD tunit
def eTyP : Tm₂ := retypeT (zpTa, zvTr) Γz eZp

end Brownfield.HZ

open Brownfield.HZ Brownfield.S2BS VIRC in
#eval (Tm.wfB 1 eZp, Tm.fnOk eZp, Tm.ok2 eZp, Tm.wfB 0 eZp, checkT Γz [true] eTyP zvTr)
open Brownfield.S2BS VIRC in
#eval (Tm.wfB 1 ZV.eZv, Tm.fnOk ZV.eZv, Tm.ok2 ZV.eZv, Tm.wfB 0 ZV.eZv, checkT Γz [true] eTyZ zvTr)
