/-
  STATUS-vir row 1010, PRICE-STEPS-DN ADDENDUM 3 (F1 and F2), against StepsCheckG after the fix: the kernel evaluates `chkG`
  (by `labelsG`/`refusedG`) and `startG` on GKProbe's tiny dispatcher (its definitions copied below under new names, ParG with
  its new field k). The dispatcher's words: 0 the label, 1 I, 2 L, 3 i, 4 l; 5 its own index.
  PREDICTED before its first build (each example must give the answer written; 0 errors in this file):
  D0  `/` on Int is `Int.ediv` (the floor for a positive divisor): (-3) / 2 = -2 and (-3) % 2 = 1 (T-division: -1 and -1).
  D1  cdiv x 2 = ⌈x / 2⌉ at x = 3, 4, 0, -1, -2: 2, 2, 0, 0, -1.
  D2  the measure at I = 0, L = 7: g = 4 at k = 2, g = 7 at k = 1.
  K1  GKProbe's GA (the step 1, rx = 10,000) at k = 1: ACCEPTED (k = 1 keeps the old acceptance).
  K2..K8  GKProbe's GB..GH at k = 1, each with GKProbe's answer (added after bf-1252, before the build that first runs them):
      GB [0], GC [0], GD [0], GE accepted, GF accepted, GG [0], GH accepted.
  P1  the step-2 loop at k = 2, rx = 10,000 (one trip per unit of g): ACCEPTED.
  P2  the same loop and rate at k = 1: REFUSED (label 0): gOk asks c / k = 2 ≤ the low end 1 (the step overshoots the test).
  P3  k = 2 with the step 1: REFUSED (label 0): k does not divide c = 1.
  P4  a start passing the constant 7 at the first label's bound place: startG gives some (_, 1, some 7) (label 1, L read as 7).
  P4g a start passing the main code's bound word lL there: some (_, 1, none) (the `gl` arm, as before).
  P5  a start passing a word that is neither (a main word nothing is known of): none.
-/
import Brownfield.StepsCheckG

open Brownfield.NSG Brownfield.NS2 Brownfield.NS VIRC

/-- GKProbe's gLoop: s := sext.p32_64 I; L' := ofInt.w64 L; t := slt s L' (or s against `test`); if t then I := I +nsw step
    and call the label again, else return. -/
def kLoop (test : WOpd) (step : W) : WCode :=
  .mop (.sext .p32_64) [.slice 1 1] <|
  .mop (.ofInt .w64) [.slice 3 1] <|
  .mop (.cmp .slt .w64) [.slice 1 1, test] <|
  .ite (.slice 0 1)
    (.mop (.chk .addNsw .w32) [.slice 4 1, .imm [step]] <|
      .app (.slice 9 1) (.cat (.slice 4 1) (.cat (.slice 0 1) (.slice 6 3))))
    (.ret (.imm [0]))

def kBox : Box := ⟨0, 2 ^ 64, 0, 2 ^ 64⟩
def kEnt (rx : Nat) : EntG := ⟨1, 2, 3, 4, false, 10000, rx, 0, kBox⟩
def kP (k : Nat) (T : List EntG) : ParG := ⟨1, 0, 5, T, true, k⟩

def okK (k : Nat) (T : List EntG) (body : WCode) : Bool := labelsG (kP k T) body T 0
def refK (k : Nat) (T : List EntG) (body : WCode) : List Nat := refusedG (kP k T) body T 0

/-- A main code of three words (0 the length, 1 the bound, 2 unknown) that calls label 1 with I := 0, i := 0, the length its
    word 0, and `bnd` at the bound's place. -/
def kMain (bnd : WOpd) : WCode :=
  .app (.imm [0]) (.cat (.imm [1, 0]) (.cat bnd (.cat (.imm [0]) (.slice 0 1))))

def kT : List EntG := [kEnt 10000, kEnt 10000]

/-- GKProbe's gStart, gBody3 and entries, copied. -/
def kStart (k I0 i0 : W) : WCode :=
  .app (.slice 5 1) (.cat (.imm [k, I0]) (.cat (.slice 2 1) (.cat (.imm [i0]) (.slice 4 1))))
def kBody3 (l0 l1 l2 : WCode) : WCode :=
  .ite (.arith .eq (.slice 0 1) (.imm [0])) l0 (.ite (.arith .eq (.slice 0 1) (.imm [1])) l1 l2)
def kBox1 : Box := ⟨1, 2 ^ 64, 0, 2 ^ 64⟩
def kEStart : EntG := ⟨1, 2, 3, 4, true, 30000, 10000, 0, kBox1⟩
def kERet (zi : Bool) : EntG := ⟨1, 2, 3, 4, zi, 10000, 0, 0, kBox⟩
def kRet0 : WCode := .ret (.imm [0])

-- D0
example : (-3 : Int) / 2 = -2 ∧ (-3 : Int) % 2 = 1 := by decide +kernel
-- D1
example : cdiv 3 2 = 2 ∧ cdiv 4 2 = 2 ∧ cdiv 0 2 = 0 ∧ cdiv (-1) 2 = 0 ∧ cdiv (-2) 2 = -1 := by decide +kernel
-- D2
example : (LPG.mk 0 7 0 0 2).g = 4 ∧ (LPG.mk 0 7 0 0 1).g = 7 := by decide +kernel
-- K1
example : okK 1 [kEnt 10000] (kLoop (.slice 0 1) 1) = true := by decide +kernel
-- K2 (GB)
example : refK 1 [kEnt 1] (kLoop (.slice 0 1) 1) = [0] := by decide +kernel
-- K3 (GC)
example : refK 1 [kEnt 10000] (kLoop (.imm [5]) 1) = [0] := by decide +kernel
-- K4 (GD)
example : refK 1 [kEnt 10000] (kLoop (.slice 0 1) (BitVec.ofInt 64 (-1))) = [0] := by decide +kernel
-- K5 (GE)
example : okK 1 [kEStart, kEnt 10000] (kBody3 (kStart 1 0 0) (kLoop (.slice 0 1) 1) kRet0) = true := by decide +kernel
-- K6 (GF)
example : okK 1 [kEStart, kEnt 10000, kERet true] (kBody3 (kStart 2 0 0) (kLoop (.slice 0 1) 1) kRet0) = true := by
  decide +kernel
-- K7 (GG)
example : refK 1 [kEStart, kEnt 10000, kERet true] (kBody3 (kStart 2 1 0) (kLoop (.slice 0 1) 1) kRet0) = [0] := by
  decide +kernel
-- K8 (GH)
example : okK 1 [kEStart, kEnt 10000, kERet false] (kBody3 (kStart 2 1 0) (kLoop (.slice 0 1) 1) kRet0) = true := by
  decide +kernel
-- P1
example : okK 2 [kEnt 10000] (kLoop (.slice 0 1) 2) = true := by decide +kernel
-- P2
example : refK 1 [kEnt 10000] (kLoop (.slice 0 1) 2) = [0] := by decide +kernel
-- P3
example : refK 2 [kEnt 10000] (kLoop (.slice 0 1) 1) = [0] := by decide +kernel
-- P4
example : (startG (kP 2 kT) (kMain (.imm [7])) 3 0 1).map (fun r => r.2) = some (1, some 7) := by decide +kernel
-- P4g
example : (startG (kP 2 kT) (kMain (.slice 1 1)) 3 0 1).map (fun r => r.2) = some (1, none) := by decide +kernel
-- P5
example : startG (kP 2 kT) (kMain (.slice 2 1)) 3 0 1 = none := by decide +kernel
