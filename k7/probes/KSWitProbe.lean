/-
  O95 compiler, STATUS-vir row 657 owed (b), the 156th head: the PROBE before the witnesses for the k7 five (K7/DriverKS.lean).
  It prints the closed sizes the witnesses' placement needs, at ilen 15 and code base 0x400000 (RouterConcrete's choice):
  the CHECKED lowering (`ctxOf`, `lower3`) of the router F and of DEFLATE's stepT, the loop at H, and DEFLATE's region length.
  Nothing is proved here; the witnesses' predictions are written from these numbers, after this build.
-/
import K7.DriverKS

open VIRL1 VIRL2 VIRC K5 S3 VIRDeflate VIRDeflate.Step

/-- (table length, code bytes, instruction count, needW main, max needW over the table, envM main 2, frD main, stub bytes). -/
def sizes (e : Tm₂) : Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat :=
  let T := (lower2T [tcap] e []).2
  let M := (lower2T [tcap] e []).1
  let C := ctxOf (fun _ => 15) T M 0x400000
  (T.length, bytes C (allCode C T M), (allCode C T M).length, needW M, (T.map (fun x => needW x.2)).foldl max 0,
    envM M 2, frD M, bytes C (stubHead C))

#eval sizes VIRL3.F
#eval sizes stepT
#eval let C := ctxOf (fun _ => 15) (lower2T [tcap] VIRL3.F []).2 (lower2T [tcap] VIRL3.F []).1 0x400000
  (bytes C (loopCode 0x400000 0x1000FFF0 0x5F000 0x4FFFB), (loopCode 0x400000 0x1000FFF0 0x5F000 0x4FFFB).length)
#eval (L0 0 0, X0 0 0)
