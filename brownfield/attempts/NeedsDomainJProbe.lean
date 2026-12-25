/-
  STATUS-vir row 760 (the hardened `p1_value_needs_domain`), a MEASUREMENT before its pin. The plain twin refutes p1 on V2 over
  T's plain term (`p1_refuted_V2`, fuel 500); RefuteJ's `p1_refuted_V2j` over the hardened `_mcj` term (stuck from step 297).
  Row 756's `unesc_item5_j` is over the hardened CAP-VAR instance `eUpj'` (caps as Γ₀ variables, closed by substitution), a
  different term. Measured here, for `lowerT (eUpj' bV2.length LuV2 0 kV2)` on `wst bV2 LuV2`: the least fuel at which the run
  is stuck at the plain refutation's own probe (cap bV2.length, index 4), whether it is stuck there at fuel 500, and
  `Fragment.ok`; controls: the `_mcj` term's least fuel (RJ-1: 297), and V3 (the no-bug input) FINISHING over `eUpj'`.
-/
import Brownfield.GreenUnescD6P1CvJV
import Brownfield.RefuteJ

open VIRC VIRL1 VIRL2 in
#eval (Fragment.ok (Brownfield.UPJ.eUpj' Brownfield.SRD.bV2.length Brownfield.SRD.LuV2 0 Brownfield.SRD.kV2),
       (List.range 1200).find? (fun k => Brownfield.SR.stuckAt Brownfield.SRD.bV2.length 4
          (Brownfield.runIR k (.run (lowerT (Brownfield.UPJ.eUpj' Brownfield.SRD.bV2.length Brownfield.SRD.LuV2 0
            Brownfield.SRD.kV2)) [] [], Brownfield.SR.wst Brownfield.SRD.bV2 Brownfield.SRD.LuV2))),
       Brownfield.SR.stuckAt Brownfield.SRD.bV2.length 4
          (Brownfield.runIR 500 (.run (lowerT (Brownfield.UPJ.eUpj' Brownfield.SRD.bV2.length Brownfield.SRD.LuV2 0
            Brownfield.SRD.kV2)) [] [], Brownfield.SR.wst Brownfield.SRD.bV2 Brownfield.SRD.LuV2)),
       (List.range 1200).find? (fun k => Brownfield.SR.stuckAt Brownfield.SRD.bV2.length 4
          (Brownfield.runIR k (.run (Brownfield.tl_unesc_packed_mcj Brownfield.SRD.bV2.length Brownfield.SRD.LuV2 0
            Brownfield.SRD.kV2) [] [], Brownfield.SR.wst Brownfield.SRD.bV2 Brownfield.SRD.LuV2))),
       Brownfield.SR.doneB (Brownfield.runIR 800 (.run (lowerT (Brownfield.UPJ.eUpj' Brownfield.SRD.bV3.length
            Brownfield.SRD.LuV3 0 Brownfield.SRD.kV3)) [] [], Brownfield.SR.wst Brownfield.SRD.bV3 Brownfield.SRD.LuV3)))
