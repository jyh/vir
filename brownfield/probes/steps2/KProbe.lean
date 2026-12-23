/-
  STATUS-vir row 1010, arm A's probe (after bf-1239 built StepsCheckK.lean green): the axioms of its four theorems, and that the
  kernel evaluates `chkK` through a let-block (its continuation is a closure: a well-founded definition would not reduce).
  K1: a let-block that branches on an unknown word and returns on both arms, its continuation a return: accepted at a large price,
      refused at a small one.
  K2: a let-block whose only return follows a load at index -1, its continuation a call of an unknown label (which chkK refuses):
      ACCEPTED, because the load is a FAULT leaf and the continuation is never reached.
  K3: as K2 with the index 0: REFUSED, because now the return is reached and the continuation is checked.
-/
import Brownfield.StepsCheckK

open Brownfield.NSK Brownfield.NSL Brownfield.NS2 Brownfield.NS VIRC

#print axioms Brownfield.NSK.chkLet_sound
#print axioms Brownfield.NSK.chkK_sound
#print axioms Brownfield.NSK.cheap_labelK
#print axioms Brownfield.NSK.cheap_mainK

def kP : ParL := ⟨1, 0, 1, [], false, false⟩
def kB : Box := ⟨0, 0, 0, 0⟩
def kLet1 : WCode := .letE (.ite (.slice 0 1) (.ret (.imm [5])) (.ret (.imm [6]))) (.ret (.slice 0 1))
def kLet2 (i : W) : WCode := .letE (.load 0 (.imm [i]) (.ret (.imm [0]))) (.app (.slice 3 1) (.imm []))

example : chkK kP 100000 0 0 false kLet1 [.top] kB 0 = true := by decide +kernel
example : chkK kP 5 0 0 false kLet1 [.top] kB 0 = false := by decide +kernel
example : chkK kP 100000 0 0 false (kLet2 (BitVec.ofInt 64 (-1))) [.top, .top, .top, .top] kB 0 = true := by decide +kernel
example : chkK kP 100000 0 0 false (kLet2 0) [.top, .top, .top, .top] kB 0 = false := by decide +kernel
