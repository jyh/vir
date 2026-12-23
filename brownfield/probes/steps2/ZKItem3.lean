/-
  STATUS-vir row 1024, PRICE-STEPS-Z-K item 3 (a claim with no dst capability), its control, written BEFORE the rule: a label
  that loads the cell at its index, tests its low byte and, where it is not 0, calls label 1 with the same words (Z-CALL mode (i),
  offset 0), in a program whose words hold NO dst capability, as c-ares's count. A claim says "no dst" by naming dst positions
  past the words (9 here). The rule: Z-CALL (i) needs the callee's dst words to be the caller's, unless the callee's dst length
  position is past the call's words; then the callee's dst length is 0 and ZP's dst clause holds of no cell.
    G  five words, both claims with no dst, callee z >= 2: accepted (THE NEW RULE);
    H  as G, callee z >= 3: refused (the test gives 2; Z is still checked);
    E  six words, the caller with no dst, the callee naming word 5 as its dst base and length: refused (the caller has no dst
       word to hand on).
  On StepsCheckZK as of 0af43fcc (item 2, no item 3), G must be RED and H, E green.
-/
import Brownfield.StepsCheckZK

set_option autoImplicit false

namespace Brownfield.P1024I3
open VIRC Brownfield.NS2 Brownfield.NSZK

/-- x word 1, index 2, src base 3 and length 4, dst base pdb and length pdl; ZP everywhere. -/
def ent3 (zin a pdb pdl : Nat) : EntZ := ⟨1, 2, 4, 3, pdb, pdl, false, 2 ^ 64, a, 0, 1, ⟨0, 2 ^ 64, zin, 2 ^ 64⟩⟩

def par3 (n : Nat) (e0 e1 : EntZ) : ParZ := ⟨1, 0, n, [e0, e1], true, true, true⟩

/-- Load the cell at the index, test its low byte; where it is 0 return, else call label 1 with the same n words. -/
def frag3 (n : Nat) : WCode :=
  .load 3 (.slice 2 1)
    (.mop (.ofInt .w8) [.slice 0 1]
      (.mop (.cmp .eq .w8) [.slice 0 1, .imm [0]]
        (.ite (.slice 0 1) (.ret (.imm [])) (.app (.imm [0]) (.cat (.imm [1]) (.slice 4 (n - 1)))))))

def verdict3 (n : Nat) (e0 e1 : EntZ) : Bool :=
  chkZ (par3 n e0 e1) e0.a e0.rx e0.rz e0.zi e0.zx (frag3 n) (entryZ (par3 n e0 e1) 0 e0) (zkB true e0.zx e0.B) 0

theorem zk_i3_G : verdict3 5 (ent3 1 10000 9 9) (ent3 2 0 9 9) = true := by decide +kernel
theorem zk_i3_H : verdict3 5 (ent3 1 10000 9 9) (ent3 3 0 9 9) = false := by decide +kernel
theorem zk_i3_E : verdict3 6 (ent3 1 10000 9 9) (ent3 2 0 5 5) = false := by decide +kernel

end Brownfield.P1024I3
