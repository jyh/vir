/-
  Rows 1000 and 1001 (DESIGN-WRAPPER-CODE.md, step 3): the memory that the wrapper leaves at the call holds the store's cells.
  - `fbW`, `fgW`, `fsW`: the contents of the three regions, from the caller's memory and registers: the bytes of buf (and 0 in the last cell),
    the caller's 256 words at w, the seven saved registers;
  - `memF`: the memory at the call: the saves, the control block and ENV (three `putN` blocks, WrapPro.lean), the copy (`putN`, WrapLoop.lean),
    the zero cell, the return address at rsp0;
  - `rep_final`: `Rep` of the store's `scaleMem` in it, at every live cell, when the bytes of buf lie apart from the work area (`BufApart`).
-/
import Brownfield.WrapLay
import Brownfield.WrapPro
import Brownfield.WrapMem

namespace Brownfield.WR
open VIRC X86 S3 VIRL2 Brownfield.BH Brownfield.LoaderB Brownfield.WS Brownfield.WL Brownfield.WM

def fbW (m0 : Mem) (buf w : W) (n : Nat) : Int → Int := fun q =>
  if q - bB w < n then ((m0.read (buf + BitVec.ofNat 64 (q - bB w).toNat)).toNat : Int) else 0

def fgW (m0 : Mem) (w : W) : Int → Int := fun q => (rd m0 (w + BitVec.ofNat 64 (8 * (q - gB w).toNat))).toInt

def fsW (regs : Regs) (w : W) : Int → Int := fun q => (regs.get (savReg (q - fB w).toNat)).toInt

/-- The memory below the copy: the saves, the control block, ENV. -/
def mem3 (m0 : Mem) (regs : Regs) (w crc len : W) : Mem :=
  putN (fenv w crc len) (w + BitVec.ofNat 64 4328) (putN (fcb w) (w + BitVec.ofNat 64 2064) (putN (fun k => regs.get (savReg k)) (w + BitVec.ofNat 64 2080) m0 7) 2) 6

/-- The memory at the call. -/
def memF (m0 : Mem) (regs : Regs) (w buf crc len X : W) (n : Nat) : Mem :=
  ((putN (cellOf (mem3 m0 regs w crc len) buf) (w + BitVec.ofNat 64 4504) (mem3 m0 regs w crc len) n).writeSize .q (w + BitVec.ofNat 64 4504 + BitVec.ofNat 64 n * 8) (BitVec.ofNat 64 0)).writeSize
    .q (w + BitVec.ofNat 64 4496) X

/-- The bytes of buf lie apart from the work area. -/
def BufApart (buf w : W) (n : Nat) : Prop := buf.toNat + n ≤ 2 ^ 64 ∧ (buf.toNat + n ≤ w.toNat ∨ w.toNat + 4504 + 8 * (n + 1) ≤ buf.toNat)

theorem wtoNat {w : W} {c : Nat} (h : w.toNat + c < 2 ^ 64) : (w + (BitVec.ofNat 64 c)).toNat = w.toNat + c := add_toNat h

/-- A byte of buf, under the three blocks below the copy, is the caller's. -/
theorem read_mem3 {m0 : Mem} {regs : Regs} {w buf crc len : W} {n : Nat} (h : WorkOk w n) (hb : BufApart buf w n) {k : Nat} (hk : k < n) :
    (mem3 m0 regs w crc len).read (buf + BitVec.ofNat 64 k) = m0.read (buf + BitVec.ofNat 64 k) := by
  obtain ⟨h8, hf⟩ := h
  obtain ⟨hb1, hb2⟩ := hb
  have ek : (buf + BitVec.ofNat 64 k).toNat = buf.toNat + k := add_toNat (by omega)
  unfold mem3
  rw [read_putN_far _ _ _ _ _ (by rw [wtoNat (by omega)]; omega) (by rw [wtoNat (by omega), ek]; omega),
    read_putN_far _ _ _ _ _ (by rw [wtoNat (by omega)]; omega) (by rw [wtoNat (by omega), ek]; omega),
    read_putN_far _ _ _ _ _ (by rw [wtoNat (by omega)]; omega) (by rw [wtoNat (by omega), ek]; omega)]

theorem cell_eq {w : W} {q : Int} {c i : Nat} (h : w.toNat + c + 8 * i < 2 ^ 64) (hb : (scaleLay q).toNat = w.toNat + c) :
    cellAddr (scaleLay q) (BitVec.ofNat 64 i) = w + BitVec.ofNat 64 c + BitVec.ofNat 64 (8 * i) := by
  apply BitVec.eq_of_toNat_eq
  rw [cellAddr_toNat _ _ (by omega), hb, wtoNat (by rw [wtoNat (by omega)]; omega), wtoNat (by omega)]

/-- **rep_final.** -/
theorem rep_final {m0 : Mem} {regs : Regs} {w buf crc len X : W} {n : Nat} (h : WorkOk w n) (hb : BufApart buf w n) :
    VIRBridge.Rep (scaleMem (wst w n (fbW m0 buf w n) (fgW m0 w) (fsW regs w))) (memF m0 regs w buf crc len X n)
      (VIRBridge.Live (wst w n (fbW m0 buf w n) (fgW m0 w) (fsW regs w)) scaleLay) := by
  intro a ha
  obtain ⟨q, m, i, hq, hi, rfl⟩ := ha
  have h' := h
  obtain ⟨h8, hf⟩ := h'
  obtain ⟨hb1, hb2⟩ := hb
  rw [wst, st3_R] at hq
  -- the bounds of every block
  have bF : ((w + BitVec.ofNat 64 4504) + BitVec.ofNat 64 n * 8 : W).toNat = w.toNat + 4504 + 8 * n := by
    rw [ofNat_mul8 n, wtoNat (by rw [wtoNat (by omega)]; omega), wtoNat (by omega)]
  unfold scaleMem memF
  simp only [Mem.writeSize, Size.bytes]
  split_ifs at hq with g1 g2 g3 <;> cases hq
  · -- a cell of the copy
    subst g1
    have hb' : (scaleLay (bB w)).toNat = w.toNat + 4504 := by rw [scaleLay_bB h, wtoNat (by omega)]
    have ea := cell_eq (c := 4504) (i := i) (by omega) hb'
    have et : (w + BitVec.ofNat 64 4504 + BitVec.ofNat 64 (8 * i)).toNat = w.toNat + 4504 + 8 * i := by
      rw [wtoNat (by rw [wtoNat (by omega)]; omega), wtoNat (by omega)]
    have hq8 : (((cellAddr (scaleLay (bB w)) (BitVec.ofNat 64 i)).toNat / 8 : Nat) : Int) = bB w + i := by
      rw [ea, et]; unfold bB; omega
    rw [hq8, wst, st3_H, if_pos (show Store.InRegion (bB w + i) (bB w) (n + 1) by unfold Store.InRegion; omega), Option.getD_some, ea]
    rw [VIRBridge.readN_writeN_apart _ _ _ _ (apart_toNat (by rw [wtoNat (by omega)]; omega) (by rw [et]; omega)
      (by rw [wtoNat (by omega), et]; omega))]
    unfold fbW
    simp only [add_sub_cancel_left]
    by_cases hin : i < n
    · rw [if_pos (by omega), VIRBridge.readN_writeN_apart _ _ _ _ (apart_toNat (by rw [bF]; omega) (by rw [et]; omega) (by rw [bF, et]; omega))]
      show (putN (cellOf (mem3 m0 regs w crc len) buf) (w + BitVec.ofNat 64 4504) (mem3 m0 regs w crc len) n).readN
        (w + BitVec.ofNat 64 4504 + BitVec.ofNat 64 (8 * i)) 8 = _
      rw [putN_at _ _ _ _ _ hin (by rw [wtoNat (by omega)]; omega), cellOf, read_mem3 ⟨h8, hf⟩ ⟨hb1, hb2⟩ hin, ofInt_byte]
      simp
    · have hin' : i = n := by omega
      subst hin'
      rw [if_neg (by omega)]
      have ez : w + BitVec.ofNat 64 4504 + BitVec.ofNat 64 i * 8 = w + BitVec.ofNat 64 4504 + BitVec.ofNat 64 (8 * i) := by
        rw [ofNat_mul8 i]
      rw [← ez, VIRBridge.readN_writeN]; rfl
  · -- a cell of the table
    subst g2
    have hg' : (scaleLay (gB w)).toNat = w.toNat + 0 := by rw [scaleLay_gB h]; rfl
    have ea := cell_eq (c := 0) (i := i) (by omega) hg'
    have et : (w + BitVec.ofNat 64 0 + BitVec.ofNat 64 (8 * i)).toNat = w.toNat + 0 + 8 * i := by
      rw [wtoNat (by rw [wtoNat (by omega)]; omega), wtoNat (by omega)]
    have hq8 : (((cellAddr (scaleLay (gB w)) (BitVec.ofNat 64 i)).toNat / 8 : Nat) : Int) = gB w + i := by
      rw [ea, et]; unfold gB; omega
    rw [hq8, wst, st3_H, if_neg (show ¬ Store.InRegion (gB w + i) (bB w) (n + 1) by unfold Store.InRegion bB gB; omega),
      if_pos (show Store.InRegion (gB w + i) (gB w) 256 by unfold Store.InRegion; omega), Option.getD_some, ea]
    rw [VIRBridge.readN_writeN_apart _ _ _ _ (apart_toNat (by rw [wtoNat (by omega)]; omega) (by rw [et]; omega)
      (by rw [wtoNat (by omega), et]; omega))]
    rw [VIRBridge.readN_writeN_apart _ _ _ _ (apart_toNat (by rw [bF]; omega) (by rw [et]; omega) (by rw [bF, et]; omega))]
    rw [putN_far _ _ _ _ _ (by rw [wtoNat (by omega)]; omega) (by rw [et]; omega) (by rw [wtoNat (by omega), et]; omega)]
    unfold mem3
    rw [putN_far _ _ _ _ _ (by rw [wtoNat (by omega)]; omega) (by rw [et]; omega) (by rw [wtoNat (by omega), et]; omega),
      putN_far _ _ _ _ _ (by rw [wtoNat (by omega)]; omega) (by rw [et]; omega) (by rw [wtoNat (by omega), et]; omega),
      putN_far _ _ _ _ _ (by rw [wtoNat (by omega)]; omega) (by rw [et]; omega) (by rw [wtoNat (by omega), et]; omega)]
    unfold fgW
    have ei : (gB w + (i : Int) - gB w).toNat = i := by omega
    rw [ei, BitVec.ofInt_toInt]
    have e0 : w + BitVec.ofNat 64 0 + BitVec.ofNat 64 (8 * i) = w + BitVec.ofNat 64 (8 * i) := by
      apply BitVec.eq_of_toNat_eq; rw [et, wtoNat (by omega)]; omega
    rw [e0]; rfl
  · -- a saved register
    subst g3
    have hf' : (scaleLay (fB w)).toNat = w.toNat + 2080 := by rw [scaleLay_fB h, wtoNat (by omega)]
    have ea := cell_eq (c := 2080) (i := i) (by omega) hf'
    have et : (w + BitVec.ofNat 64 2080 + BitVec.ofNat 64 (8 * i)).toNat = w.toNat + 2080 + 8 * i := by
      rw [wtoNat (by rw [wtoNat (by omega)]; omega), wtoNat (by omega)]
    have hq8 : (((cellAddr (scaleLay (fB w)) (BitVec.ofNat 64 i)).toNat / 8 : Nat) : Int) = fB w + i := by
      rw [ea, et]; unfold fB; omega
    rw [hq8, wst, st3_H, if_neg (show ¬ Store.InRegion (fB w + i) (bB w) (n + 1) by unfold Store.InRegion bB fB; omega),
      if_neg (show ¬ Store.InRegion (fB w + i) (gB w) 256 by unfold Store.InRegion gB fB; omega),
      if_pos (show Store.InRegion (fB w + i) (fB w) 7 by unfold Store.InRegion; omega), Option.getD_some, ea]
    rw [VIRBridge.readN_writeN_apart _ _ _ _ (apart_toNat (by rw [wtoNat (by omega)]; omega) (by rw [et]; omega)
      (by rw [wtoNat (by omega), et]; omega))]
    rw [VIRBridge.readN_writeN_apart _ _ _ _ (apart_toNat (by rw [bF]; omega) (by rw [et]; omega) (by rw [bF, et]; omega))]
    rw [putN_far _ _ _ _ _ (by rw [wtoNat (by omega)]; omega) (by rw [et]; omega) (by rw [wtoNat (by omega), et]; omega)]
    unfold mem3
    rw [putN_far _ _ _ _ _ (by rw [wtoNat (by omega)]; omega) (by rw [et]; omega) (by rw [wtoNat (by omega), et]; omega),
      putN_far _ _ _ _ _ (by rw [wtoNat (by omega)]; omega) (by rw [et]; omega) (by rw [wtoNat (by omega), et]; omega),
      putN_at _ _ _ _ _ hi (by rw [wtoNat (by omega)]; omega)]
    unfold fsW
    have ei : (fB w + (i : Int) - fB w).toNat = i := by omega
    rw [ei, BitVec.ofInt_toInt]

end Brownfield.WR

#print axioms Brownfield.WR.read_mem3
#print axioms Brownfield.WR.rep_final
