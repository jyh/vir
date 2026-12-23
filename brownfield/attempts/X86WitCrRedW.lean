/-
  STATUS-vir row 744 step 5e (PREDICTIONS-HARDENED-GS-5e): a red for X86WitCr that fits the audit's 24000 MB cap. It IMPORTS the
  built object and states the driver's argument words about the object's OWN machine `cpuCr`, twice, each by `driverCall_cr`'s
  `words` proof text: `wordsCrC` as the object writes them (the control) and `wordsCrM` with the table length claimed as 255
  (the red; the object writes 256). Exactly one error is predicted, at `wordsCrM`'s arm 1.
-/
import Brownfield.S2B.X86WitCr

namespace Brownfield.S2BX
open VIRC VIRL1 VIRL2 Brownfield.S2BT Brownfield.S2BE Brownfield.LoaderB

/-- The control: the words the object writes. -/
theorem wordsCrC : S3.WordsAt cpuCr.mem layCr.env0
    [scaleLay gTCr, BitVec.ofNat 64 256, scaleLay p0Z, BitVec.ofNat 64 2] := by
  intro j hj
  match j, hj with
  | 0, _ => simp only [List.getElem_cons_zero]; decide +kernel
  | 1, _ => simp only [List.getElem_cons_succ, List.getElem_cons_zero]; decide +kernel
  | 2, _ => simp only [List.getElem_cons_succ, List.getElem_cons_zero]; decide +kernel
  | 3, _ => simp only [List.getElem_cons_succ, List.getElem_cons_zero]; decide +kernel
  | n + 4, h => simp only [List.length_cons, List.length_nil] at h; omega

/-- The red: the table length claimed as 255. -/
theorem wordsCrM : S3.WordsAt cpuCr.mem layCr.env0
    [scaleLay gTCr, BitVec.ofNat 64 255, scaleLay p0Z, BitVec.ofNat 64 2] := by
  intro j hj
  match j, hj with
  | 0, _ => simp only [List.getElem_cons_zero]; decide +kernel
  | 1, _ => simp only [List.getElem_cons_succ, List.getElem_cons_zero]; decide +kernel
  | 2, _ => simp only [List.getElem_cons_succ, List.getElem_cons_zero]; decide +kernel
  | 3, _ => simp only [List.getElem_cons_succ, List.getElem_cons_zero]; decide +kernel
  | n + 4, h => simp only [List.length_cons, List.length_nil] at h; omega

end Brownfield.S2BX
