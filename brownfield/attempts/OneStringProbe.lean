/- row 1040 (PRICE-ONE-Z-CHECKER.md, OZ1 to OZ3): the one-string claims tables, as they are, under the checker that counts NULs. A probe: no file imports it. -/
import Brownfield.StepsCheckZN
import Brownfield.S2B.X86KA1jStepsZ
import Brownfield.S2B.X86SvStepsZ

namespace Brownfield.OneString
open VIRC VIRL1 VIRL2 Brownfield.S2BX

/-- A claim of the other checker, field by field, with nz from the box's low end of Z. -/
def upK (nz : Nat → Nat) (e : NSZK.EntZ) : NSZN.EntZ :=
  ⟨e.px, e.pi, e.pl, e.pb, e.pdb, e.pdl, e.zi, e.zx, e.a, e.rx, e.rz, ⟨e.B.xl, e.B.xh, e.B.yl, e.B.yh, nz e.B.yl⟩⟩

def upS (nz : Nat → Nat) (e : NSZ.EntZ) : NSZN.EntZ :=
  ⟨e.px, e.pi, e.pl, e.pb, e.pdb, e.pdl, e.zi, e.zx, e.a, e.rx, e.rz, ⟨e.B.xl, e.B.xh, e.B.yl, e.B.yh, nz e.B.yl⟩⟩

def zero : Nat → Nat := fun _ => 0
def less1 : Nat → Nat := fun y => y - 1

def refK (nz : Nat → Nat) : List Nat := NSZN.refusedZ ⟨1, 0, 6, ka1jTZ.map (upK nz), true, true, true⟩ ka1jWBody (ka1jTZ.map (upK nz)) 0
def refS (nz : Nat → Nat) : List Nat := NSZN.refusedZ ⟨1, 0, 12, svTZ.map (upS nz), true, true, true⟩ (svWBody 4) (svTZ.map (upS nz)) 0

#eval ("c-ares, nz 0", refK zero)
#eval ("c-ares, nz = z low - 1", refK less1)
#eval ("strlcpy at 4, nz 0", refS zero)
-- control: the tables under their own checkers
#eval ("own checkers", NSZK.refusedZ ka1jPZ ka1jWBody ka1jTZ 0, NSZ.labelsZ svPZ (svWBody 4) svTZ 0)

set_option maxRecDepth 200000 in
theorem oz1_a : (refK zero).contains 1 = true := by by_kernel

set_option maxRecDepth 200000 in
theorem oz1_b : (refK less1).contains 1 = true := by by_kernel

/-- More strings than cells: no memory and no f. -/
theorem zp_needs {m : WMem} {p : NSZN.LP} (h : p.Z < p.x.toNat) : ¬ NSZN.ZP m p := fun hz => by
  have h1 : 0 + p.k.x.toNat ≤ p.k.Z := hz.1.le
  have h2 : p.k.x = p.x := rfl
  have h3 : p.k.Z = p.Z := rfl
  rw [h2, h3] at h1
  omega

/-- strlcpy with a buffer of 4 and an empty string: Z = 1. -/
theorem oz2 (m : WMem) (l b db dl : W) (f : Nat → Bool) : ¬ NSZN.ZP m ⟨BitVec.ofInt 64 4, 0, l, b, db, dl, 1, f⟩ := zp_needs (show 1 < (BitVec.ofInt 64 4).toNat by decide)

end Brownfield.OneString

#print axioms Brownfield.OneString.oz1_a
#print axioms Brownfield.OneString.oz1_b
#print axioms Brownfield.OneString.oz2
