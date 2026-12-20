/- RED COPY (row 1010, after bf-1248): every expectation of GKProbe flipped by flip_gk.py. PREDICTED, before it is built: 8 errors, one per example, at the lines of their `decide`: 50, 52, 54, 56, 58, 61, 64, 67. Nothing else. -/ /-
  STATUS-vir row 1010, arm C step 2's probe (after StepsCheckG.lean built green, x replaced by g): the kernel evaluates `chkG`
  (by `labelsG`/`refusedG`) on a tiny dispatcher whose loop test is dn_expand's form, `cmp.slt.w64 (sext.p32_64 I) (ofInt.w64 L)`,
  and whose step is `chk.addNsw.w32 I k`. The dispatcher's words: 0 the label, 1 I, 2 L, 3 i, 4 l; 5 its own index.
  GA  the loop (step +1) at rx = 10,000 per unit of g: ACCEPTED.
  GB  the same at rx = 1: REFUSED (label 0), the price.
  GC  the test against a constant 5 in place of `ofInt.w64 L`: REFUSED (label 0), no refinement, so g ≥ 1 is not known at the call.
  GD  the step -1 (counting down): REFUSED (label 0), g would go up.
  GE  a `zi` label 0 calls the loop (label 1) with I := 0 (G-ZERO): ACCEPTED.
  GF  a `zi` label 0 calls a `zi` label 2 with 0 at both index places: ACCEPTED (the new zi-callee arm).
  GG  as GF with I := 1: REFUSED (label 0), by `ziOk` only:
  GH  as GG with label 2 not `zi`: ACCEPTED (so GG's refusal is the zi arm's).
-/
import Brownfield.StepsCheckG

open Brownfield.NSG Brownfield.NS2 Brownfield.NS VIRC

/-- The loop: s := sext.p32_64 I; L' := ofInt.w64 L; t := slt s L' (or s against `test`); if t then I := I +nsw step and call
    the label again, else return. -/
def gLoop (test : WOpd) (step : W) : WCode :=
  .mop (.sext .p32_64) [.slice 1 1] <|
  .mop (.ofInt .w64) [.slice 3 1] <|
  .mop (.cmp .slt .w64) [.slice 1 1, test] <|
  .ite (.slice 0 1)
    (.mop (.chk .addNsw .w32) [.slice 4 1, .imm [step]] <|
      .app (.slice 9 1) (.cat (.slice 4 1) (.cat (.slice 0 1) (.slice 6 3))))
    (.ret (.imm [0]))

/-- A start: call label k with I := I0 and i := i0; L and l passed on. -/
def gStart (k I0 i0 : W) : WCode :=
  .app (.slice 5 1) (.cat (.imm [k, I0]) (.cat (.slice 2 1) (.cat (.imm [i0]) (.slice 4 1))))

/-- The dispatcher: label 0 runs l0, label 1 runs l1, every other label runs l2. -/
def gBody3 (l0 l1 l2 : WCode) : WCode :=
  .ite (.arith .eq (.slice 0 1) (.imm [0])) l0 (.ite (.arith .eq (.slice 0 1) (.imm [1])) l1 l2)

def gBox : Box := ⟨0, 2 ^ 64, 0, 2 ^ 64⟩
def gBox1 : Box := ⟨1, 2 ^ 64, 0, 2 ^ 64⟩
def eLoop (rx : Nat) : EntG := ⟨1, 2, 3, 4, false, 10000, rx, 0, gBox⟩
def eStart : EntG := ⟨1, 2, 3, 4, true, 30000, 10000, 0, gBox1⟩
def eRet (zi : Bool) : EntG := ⟨1, 2, 3, 4, zi, 10000, 0, 0, gBox⟩
def gP (T : List EntG) : ParG := ⟨1, 0, 5, T, true⟩

def okG (T : List EntG) (body : WCode) : Bool := labelsG (gP T) body T 0
def refG (T : List EntG) (body : WCode) : List Nat := refusedG (gP T) body T 0

def ret0 : WCode := .ret (.imm [0])

-- GA
example : okG [eLoop 10000] (gLoop (.slice 0 1) 1) = false := by decide +kernel
-- GB
example : refG [eLoop 1] (gLoop (.slice 0 1) 1) = [] := by decide +kernel
-- GC
example : refG [eLoop 10000] (gLoop (.imm [5]) 1) = [] := by decide +kernel
-- GD
example : refG [eLoop 10000] (gLoop (.slice 0 1) (BitVec.ofInt 64 (-1))) = [] := by decide +kernel
-- GE
example : okG [eStart, eLoop 10000] (gBody3 (gStart 1 0 0) (gLoop (.slice 0 1) 1) ret0) = false := by decide +kernel
-- GF
example : okG [eStart, eLoop 10000, eRet true] (gBody3 (gStart 2 0 0) (gLoop (.slice 0 1) 1) ret0) = false := by
  decide +kernel
-- GG
example : refG [eStart, eLoop 10000, eRet true] (gBody3 (gStart 2 1 0) (gLoop (.slice 0 1) 1) ret0) = [] := by
  decide +kernel
-- GH
example : okG [eStart, eLoop 10000, eRet false] (gBody3 (gStart 2 1 0) (gLoop (.slice 0 1) 1) ret0) = false := by
  decide +kernel
