/-
  The Lean source's answers on the second population of S4 for DEFLATE (PREDICTIONS-S4-DEFLATE-COVER.md, CS2): `VIRDeflate.run`, the function
  that the statement of `S4D.deflate_at` names, evaluated. No theorem.
  Environment: S4_TABLE = the streams (name TAB file TAB reading TAB OUTMAX), S4_OUT = the answers (name TAB reading TAB ok TAB size, or
  name TAB reading TAB error TAB reason); the bytes of an accepted stream go to S4_OUT.d/name.reading.bin.
-/
import VIRDeflate.Spec

open VIRDeflate

def coverMain : IO Unit := do
  let some t ← IO.getEnv "S4_TABLE" | throw (IO.userError "S4_TABLE is not set")
  let some out ← IO.getEnv "S4_OUT" | throw (IO.userError "S4_OUT is not set")
  IO.FS.createDirAll (out ++ ".d")
  let h ← IO.FS.Handle.mk out .write
  let mut n := 0
  for l in (← IO.FS.lines t) do
    let [name, file, lit, om] := l.splitOn "\t" | throw (IO.userError s!"a line of {t}")
    let b := (← IO.FS.readBinFile file).data.map (·.toNat)
    match run (lit == "1") b om.toNat! with
    | .ok o =>
      unless o.all (· < 256) do throw (IO.userError s!"{name}: not a byte")
      IO.FS.writeBinFile s!"{out}.d/{name}.{lit}.bin" ⟨o.map UInt8.ofNat⟩
      h.putStrLn s!"{name}\t{lit}\tok\t{o.size}"
    | .error r => h.putStrLn s!"{name}\t{lit}\terror\t{r}"
    n := n + 1
  IO.println s!"S4-COVER runs {n}"

#eval coverMain
