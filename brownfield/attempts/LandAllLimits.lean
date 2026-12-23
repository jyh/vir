/- STATUS-vir row 527, RESULTS-TARGET-LANDALL Add. 1: are land11's raised limits NEEDED by the two closed decides? Both restated at
   the default limits. Not part of the library. Declared before its build: exactly 1 error, rest_l0 at maxRecDepth. -/
import Brownfield.X86LandAll

namespace Brownfield
open VIRC VIRL1 VIRL2

theorem rest_l0 : S3.bytes (Cl 0 0) (S3.entryStub 0) + S3.bytes (Cl 0 0) (S3.exitCode S3.stFault) +
    S3.bytes (Cl 0 0) (S3.exitCode S3.stOvf) + S3.bytes (Cl 0 0) (S3.exitCode S3.stRes) + 949 +
    ((lower2T [] (eL 0 0) []).2.map fun p => S3.gsz (Cl 0 0) p.2).sum = 13280 := by
  decide

theorem needTbl00 : ∀ x ∈ (lower2T [] (eL 0 0) []).2, S3.needW x.2 ≤ layU.bufN := by decide

end Brownfield
