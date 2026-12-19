/-
  S4: print a compiled program, one line per instruction: address, length, assembler text, and Lean's own `repr` of the instruction.
  The comparison with the decoded bytes reads the `repr`; the text is only what the assembler gets. S4_PROG names the program:
    deflate (the default; PREDICTIONS-S4-DEFLATE.md)  the program of `K7.deflate_x86_NS`, `lower3 ilen T main base`, and the driver
                                                      loop at H (block H)
    router  (PREDICTIONS-S4-ROUTER.md)                the program of `K7.router_x86`, `lower3` of the router F; called, so no loop
    routeru                                           the program of `K7.router_triple_x86_proved_p`, `lower3u` of F
  `ilen` is read from a table file (text TAB length). An instruction that is not in the table has length 1 and is printed, so the
  first pass, with an empty table, gives the list of texts to measure.
  Environment: S4_PROG, S4_TABLE (either may be absent), S4_OUT, S4_BASE, S4_H, S4_X, S4_ENV0 (decimal).
-/
import K7.DriverKS
import K7.RouterProved

open VIRC VIRL1 VIRL2 X86 S3 VIRDeflate VIRDeflate.Step

namespace S4

def rg (r : GPR) : String := ((toString (repr r)).splitOn ".").getLastD "?"

def scaleN : Scale → Nat | .s1 => 1 | .s2 => 2 | .s4 => 4 | .s8 => 8

/-- `base + index*scale + disp`, the displacement signed. -/
def eaT (e : Ea) : String :=
  let parts := (match e.base with | some b => [rg b] | none => []) ++
    (match e.index with | some i => [s!"{rg i}*{scaleN e.scale}"] | none => [])
  let d := e.disp.toInt
  let ds := if d < 0 then s!" - {-d}" else s!" + {d}"
  if e.ripRel || e.seg.isSome then "?" else s!"[{" + ".intercalate parts}{ds}]"

def opT : Operand → String
  | .reg r false => rg r
  | .reg _ true => "?"
  | .mem e => "qword ptr " ++ eaT e
  | .imm v => toString v.toInt

def binT : BinKind → String
  | .add => "add" | .sub => "sub" | .and => "and" | .or => "or" | .xor => "xor" | .cmp => "cmp" | .test => "test" | _ => "?"

def ccT (c : Cc) : String := ((toString (repr c)).splitOn ".").getLastD "?"

def low8 : GPR → String | .rax => "al" | .rcx => "cl" | .rdx => "dl" | .rbx => "bl" | _ => "?"

/-- Assembler text (Intel syntax), for the forms S3 emits. `?` marks a form this printer does not know; the assembler refuses it.
    A branch is printed as its displacement, for the fixed rel32 encoding (S3-E). -/
def text : X86.Op → String
  | .mov .q d s => s!"mov {opT d}, {opT s}"
  | .bin k .q d s => s!"{binT k} {opT d}, {opT s}"
  | .imulr .q d s none => s!"imul {rg d}, {opT s}"
  | .setcc c (.reg r false) => s!"set{ccT c} {low8 r}"
  | .cmov c .q d s => s!"cmov{ccT c} {rg d}, {opT s}"
  | .lea .q d e => s!"lea {rg d}, {eaT e}"
  | .push .q s => s!"push {opT s}"
  | .pop .q d => s!"pop {opT d}"
  | .ret => "ret"
  | .jcc c d => s!"!jcc {ccT c} {d.toInt}"
  | .jmp (.rel d) => s!"!jmp {d.toInt}"
  | .call (.rel d) => s!"!call {d.toInt}"
  | _ => "?"

/-- One line: every white space character becomes a blank. -/
def flat (s : String) : String := String.ofList (s.toList.map fun c => if c.isWhitespace then ' ' else c)

def envNat (k : String) : IO Nat := do
  match (← IO.getEnv k) with
  | some v => match v.toNat? with
    | some n => pure n
    | none => throw (IO.userError s!"{k} is not a number")
  | none => throw (IO.userError s!"{k} is not set")

def main : IO Unit := do
  let base := BitVec.ofNat 64 (← envNat "S4_BASE")
  let H := BitVec.ofNat 64 (← envNat "S4_H")
  let X := BitVec.ofNat 64 (← envNat "S4_X")
  let env0 := BitVec.ofNat 64 (← envNat "S4_ENV0")
  let mut tab : Std.HashMap String Nat := {}
  if let some f ← IO.getEnv "S4_TABLE" then
    for l in (← IO.FS.lines f) do
      if let [t, n] := l.splitOn "\t" then
        tab := tab.insert t (n.toNat?.getD 0)
  let some out ← IO.getEnv "S4_OUT" | throw (IO.userError "S4_OUT is not set")
  let tb := tab
  let ilen : X86.Op → Nat := fun o => max 1 (tb.getD (text o) 1)
  let prog := (← IO.getEnv "S4_PROG").getD "deflate"
  unless ["deflate", "router", "routeru"].contains prog do throw (IO.userError s!"S4_PROG: unknown program {prog}")
  let L := if prog == "deflate" then lower2T [tcap] stepT [] else lower2T [tcap] VIRL3.F []
  let (C, P) := if prog == "routeru" then (ctxOfU ilen L.2 L.1 base, lower3u ilen L.2 L.1 base)
    else (ctxOf ilen L.2 L.1 base, lower3 ilen L.2 L.1 base)
  let loop := if prog == "deflate" then asm C H (loopCode base env0 X H) else []
  let h ← IO.FS.Handle.mk out .write
  let mut n := 0
  for (kind, l) in [("P", P.code), ("H", loop)] do
    for (a, i) in l do
      h.putStrLn s!"{kind}\t{a.toNat}\t{i.len}\t{text i.op}\t{flat (toString (repr i.op))}"
      n := n + 1
  h.putStrLn s!"END\t{n}\t{bytes C (allCode C L.2 L.1)}\tbase={base.toNat} H={H.toNat} X={X.toNat} env0={env0.toNat} fault={C.fault.toNat} ovf={C.ovf.toNat} res={C.res.toNat} main={(mainAddr C).toNat} tbl={L.2.length} needMain={needW L.1} needTbl={L.2.map (needW ·.2)}"
  IO.println s!"S4-EMIT {prog} lines {n} bytes {bytes C (allCode C L.2 L.1)} stubRet {(base + BitVec.ofNat 64 (bytes C (stubHead C))).toNat}"

end S4

#eval S4.main
