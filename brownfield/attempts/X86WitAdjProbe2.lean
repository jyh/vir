/-
  STATUS-vir row 748, the second probe before the witness pin: bf-632's needs `#eval` (attempts/X86WitAdjProbe.lean, line 46)
  failed on `layZ.bufN` (its `open` lacked Brownfield.S2BX, where `layZ` lives). The same reading, with that namespace open: the
  buffer need of the hardened term `eTyAj 1 2` and, as the CONTROL, the plain `eTyA 1 2` (whose needMainAd/needTblAd hold at layZ).
-/
import Brownfield.S2B.X86WitAd
import Brownfield.S2B.X86Avj

open VIRC VIRL1 VIRL2 Brownfield.S2BS Brownfield.S2BX in
#eval ((S3.needW (lower2T Γaj (eTyAj 1 ((2 : Nat) : Int)) []).1,
    (lower2T Γaj (eTyAj 1 ((2 : Nat) : Int)) []).2.map (fun x => S3.needW x.2)),
  (S3.needW (lower2T Γa (eTyA 1 ((2 : Nat) : Int)) []).1, (lower2T Γa (eTyA 1 ((2 : Nat) : Int)) []).2.map (fun x => S3.needW x.2)),
  layZ.bufN)
