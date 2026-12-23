/-
  STATUS-vir row 1010, PRICE-STEPS-DN arm C, the risky part first: the four word facts a 32-bit gap measure needs, each proved
  against the word machine's own `decWL`, `MOp.apply` and `encW` (a `bits w` value is one word, zero-extended; decW truncates).
  I32 x is the word x read as a signed 32-bit number, `(x.setWidth 32).toInt`.
  G1 `chk.addNsw.w32` that does not fault adds exactly: I32 (encW r) = I32 x + I32 d.
  G2 `sext.p32_64` keeps the number: (encW r).toInt = I32 x.
  G3 `ofInt.w64` of an int word gives the word back: encW r = w.
  G4 `cmp.slt.w64` is the order of toInt: encW r = boolW (s.toInt < l.toInt).
  A probe: nothing here is used yet; the twin (arm C) will restate what it needs.
-/
import Brownfield.StepsCheckL

namespace Brownfield.PG
open VIRC S3

theorem g1_addNsw {x d : W} {cs : List VIRL2.Const} {r : VIRL2.Const}
    (hd : decWL [.bits .w32, .bits .w32] [x, d] = some cs) (hr : (VIRL2.MOp.chk .addNsw .w32).apply cs = some r) :
    ((encW r).setWidth 32 : BitVec 32).toInt = (x.setWidth 32 : BitVec 32).toInt + (d.setWidth 32 : BitVec 32).toInt := by
  obtain ⟨y, z, he, rfl⟩ := decWL_bin hd
  simp only [List.cons.injEq, and_true] at he
  obtain ⟨rfl, rfl⟩ := he
  simp only [VIRL2.MOp.apply, VIRL2.Const.asBits, VIRL2.Chk.ap, VIRL2.fitsS, dite_true, Option.bind_eq_bind,
    Option.bind_some, Option.pure_def] at hr
  split at hr
  · rename_i hf
    simp only [Option.bind_some, Option.some.injEq] at hr
    subst hr
    show ((BitVec.setWidth 64 (BitVec.setWidth 32 x + BitVec.setWidth 32 d : BitVec 32)).setWidth 32 : BitVec 32).toInt = _
    rw [BitVec.setWidth_setWidth_of_le _ (by omega), BitVec.setWidth_eq, BitVec.toInt_add]
    have h31 : (2 : Int) ^ (32 - 1) = 2147483648 := by decide
    have hm : ((2 ^ 32 : Nat) : Int) = 4294967296 := by decide
    simp only [VIRL2.Width.n, decide_eq_true_eq, h31] at hf
    apply Int.bmod_eq_of_le <;> simp only [hm] <;> omega
  · simp at hr

theorem g2_sext {x : W} {cs : List VIRL2.Const} {r : VIRL2.Const}
    (hd : decWL [.bits .w32] [x] = some cs) (hr : (VIRL2.MOp.sext .p32_64).apply cs = some r) :
    (encW r).toInt = (x.setWidth 32 : BitVec 32).toInt := by
  obtain ⟨y, he, rfl⟩ := decWL_un hd
  simp only [List.cons.injEq, and_true] at he
  subst he
  simp only [VIRL2.MOp.apply, VIRL2.Const.asBits, VIRL2.WPair.lo, VIRL2.WPair.hi, dite_true, Option.bind_eq_bind,
    Option.bind_some, Option.pure_def, Option.some.injEq] at hr
  subst hr
  simp only [encW, VIRL2.Width.n, BitVec.setWidth_eq]
  exact BitVec.toInt_signExtend_of_le (by omega)

theorem g3_ofInt {w : W} {cs : List VIRL2.Const} {r : VIRL2.Const}
    (hd : decWL [.int] [w] = some cs) (hr : (VIRL2.MOp.ofInt .w64).apply cs = some r) : encW r = w := by
  simp only [decWL, decW, Option.bind_some, Option.map_some, Option.some.injEq] at hd
  subst hd
  simp only [VIRL2.MOp.apply, Option.some.injEq] at hr
  subst hr
  simp only [encW, VIRL2.Width.n, BitVec.setWidth_eq]
  exact BitVec.ofInt_toInt

theorem g4_slt {s l : W} {cs : List VIRL2.Const} {r : VIRL2.Const}
    (hd : decWL [.bits .w64, .bits .w64] [s, l] = some cs) (hr : (VIRL2.MOp.cmp .slt .w64).apply cs = some r) :
    encW r = boolW (decide (s.toInt < l.toInt)) := by
  obtain ⟨y, z, he, rfl⟩ := decWL_bin hd
  simp only [List.cons.injEq, and_true] at he
  obtain ⟨rfl, rfl⟩ := he
  simp only [VIRL2.MOp.apply, VIRL2.Const.asBits, dite_true, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
    Option.some.injEq] at hr
  subst hr
  simp only [encW, VIRL2.Cmp.ap, VIRL2.Width.n, BitVec.setWidth_eq, BitVec.slt]

end Brownfield.PG

#print axioms Brownfield.PG.g1_addNsw
#print axioms Brownfield.PG.g2_sext
#print axioms Brownfield.PG.g3_ofInt
#print axioms Brownfield.PG.g4_slt
