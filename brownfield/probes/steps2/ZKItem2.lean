/-
  STATUS-vir row 1024, PRICE-STEPS-Z-K item 2 (Z-LOAD at an offset), its control, written BEFORE the rule: a synthetic label in
  the shape of c-ares's label 3 (load the cell at index + c, test its low byte, and where it is not 0 call a label whose claim
  needs z >= z0), WITH dst words, so that item 3 plays no part. Seven words: label, x, index, src base, src length, dst base, dst
  length. The label's own claim has z >= zin at entry; the callee's has z >= z0; both take every x and assume ZP everywhere.
  The statements are the verdicts the rule must give (the rule: where Z >= c + 1 is known, a cell at offset c that is not 0
  gives Z >= c + 2):
    A  offset 0, zin 1, z0 2: accepted (the old Z-TEST; a positive control on the fragment itself);
    B  offset 1, zin 2, z0 3: accepted (THE NEW RULE: c-ares's 3 -> 4);
    C  offset 1, zin 2, z0 4: refused (the rule gives 3, not 4);
    D  offset 1, zin 1, z0 3: refused (Z >= 2 is not known before the test: the cell at index + 1 may lie past the zero).
  On StepsCheckZK as of 05983042 (no item 2), B must be RED and A, C, D green.
-/
import Brownfield.StepsCheckZK

set_option autoImplicit false

namespace Brownfield.P1024I2
open VIRC Brownfield.NS2 Brownfield.NSZK

/-- A label's claim and its callee's: x word 1, index 2, src base 3 and length 4, dst base 5 and length 6; ZP everywhere. -/
def ent (zin : Nat) (a : Nat) : EntZ := ⟨1, 2, 4, 3, 5, 6, false, 2 ^ 64, a, 0, 1, ⟨0, 2 ^ 64, zin, 2 ^ 64⟩⟩

def par (zin z0 : Nat) : ParZ := ⟨1, 0, 7, [ent zin 10000, ent z0 0], true, true, true⟩

/-- Load the cell at index + c, test its low byte; where it is 0 return, else call label 1 with the same words. -/
def frag (c : Nat) : WCode :=
  .load 3 (.arith .add (.slice 2 1) (.imm [BitVec.ofNat 64 c]))
    (.mop (.ofInt .w8) [.slice 0 1]
      (.mop (.cmp .eq .w8) [.slice 0 1, .imm [0]]
        (.ite (.slice 0 1) (.ret (.imm [])) (.app (.imm [0]) (.cat (.imm [1]) (.slice 4 6))))))

def verdict (c zin z0 : Nat) : Bool :=
  let P := par zin z0
  let e := ent zin 10000
  chkZ P e.a e.rx e.rz e.zi e.zx (frag c) (entryZ P 0 e) (zkB P.zknown e.zx e.B) 0

theorem zk_i2_A : verdict 0 1 2 = true := by decide +kernel
theorem zk_i2_B : verdict 1 2 3 = true := by decide +kernel
theorem zk_i2_C : verdict 1 2 4 = false := by decide +kernel
theorem zk_i2_D : verdict 1 1 3 = false := by decide +kernel

end Brownfield.P1024I2
