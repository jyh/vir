/-
  STATUS-vir row 842 (PREDICTIONS-DN-H §0): decidable equality of IR states, so the kernel can decide that an IR run is back
  where it was (`cyc_eq`, a periodic run). DERIVED here; no compiler or L2 file is edited. L2's `Store` holds two Finmaps, whose
  instance is mathlib's; `Const`, `Op` and L1's `Prim` already derive theirs.
-/
import VIRC.IR

namespace Brownfield
open VIRC VIRL2

deriving instance DecidableEq for Opd, Code
deriving instance DecidableEq for Val
deriving instance DecidableEq for St
deriving instance DecidableEq for Store

end Brownfield
