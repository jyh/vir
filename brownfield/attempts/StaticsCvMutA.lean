/-
  STATUS-vir row 571 SF5 (PREDICTIONS-S2B-STATICS): StaticsCv's `cv_link` with vs in the OTHER order, `[cap b, cap g]`. Pinned RED with
  ONE error, at its `rfl`: Γ₀'s index 0 is CAP_crc_table (g), so the swapped instance loads the table from the buffer and is not `eCv'`.
-/
import Brownfield.S2B.TypedCv
import VIRC.Compose

namespace Brownfield.S2BTMutA
open VIRC VIRL1 VIRL2 Brownfield.S2BT

set_option maxRecDepth 200000 in
theorem cv_link_swapped (crc len g b : Int) :
    raiseT (lowerT (instL 0 [.const (.cap b), .const (.cap g)] (eTy crc len))) = CVS.eCv' crc b len g := rfl

end Brownfield.S2BTMutA
