/-
  STATUS-vir row 555, PROBE (not a verdict): step crc32_z_V1's block 7 (while.body62, one round) on the block stepper and stop where
  `vrun` stops, so the table load's side goals are read from the build's own output before GreenCrc32.lean is written. Expected
  red: the stepper's `omega` cannot bound `toIntS (x &&& 255)` at the table load (ldR), so `vrun` stops there and the goal prints.
-/
import Brownfield.Stepper
import Brownfield.TL_crc32_v1

namespace Brownfield.CP
open VIRC VIRL1 VIRL2

def DlC : Tm₂ := raiseT tl_crc32_v1_body
def FatC : Atom₂ := .fix tunit tunit DlC

theorem cc_chain : tl_crc32_v1_body = chain 0 (splitN 64 tl_crc32_v1_body).1 (splitN 64 tl_crc32_v1_body).2 := rfl
example : (splitN 64 tl_crc32_v1_body).1.length = 9 := rfl

theorem FatC_subst (k : Nat) (v : Atom₂) : Atom.subst FatC k v = FatC :=
  Atom.subst_wfB FatC v (n := 0) rfl (Nat.zero_le k)

def bv (x : BitVec 64) : Atom₂ := .const (.bits .w64 x)

/-- T's state: the tag, then [crc, len, retval, crc.addr, len.addr], buf.addr's offset, buf's and crc_table's capabilities. -/
def sC (k : Nat) (c l rv ca la : BitVec 64) (o b t : Int) : Atom₂ :=
  .pair (.const (.int k)) (.pair (bv c) (.pair (bv l) (.pair (bv rv) (.pair (bv ca) (.pair (bv la) (.pair (.const (.int o))
    (.pair (.const (.cap b)) (.pair (.const (.cap t)) (.const (.int 0))))))))))

def PostC (b t : Int) (Lb : Nat) (fb ft : Int → Int) : Atom₂ → Assn := fun _ => RegionAt b Lb fb ∗ RegionAt t 256 ft

def TC (b t : Int) (Lb : Nat) (fb ft : Int → Int) (k : Nat) (c l rv ca la : BitVec 64) (o : Int) : Prop :=
  Triple (RegionAt b Lb fb ∗ RegionAt t 256 ft) (.app FatC (sC k c l rv ca la o b t)) (PostC b t Lb fb ft)

theorem goC {P : Assn} {Q : Atom₂ → Assn} {a v : Atom₂} {c : Code} (k : Nat) (ha : Atom.eval a = some v)
    (hv : Atom.eval (.fst (Atom.subst v 0 FatC)) = some (.const (.int k)))
    (hb : (splitN 64 tl_crc32_v1_body).1[k]? = some c)
    (h : Triple P (((raiseT c).subst 0 v).subst 0 FatC) Q) : Triple P (.app FatC a) Q :=
  enter k cc_chain ha hv hb h

/-- The probe: block 7 from o with 0 ≤ o < Lb, every value slot free. Expected to stop at the table load. -/
theorem c7probe (b t : Int) (Lb : Nat) (fb ft : Int → Int) (c l rv ca la : BitVec 64) (o : Int) (ho : 0 ≤ o) (hoL : o < Lb) :
    TC b t Lb fb ft 7 c l rv ca la o := by
  unfold TC; refine goC 7 rfl rfl rfl ?_; vrun FatC_subst
  done

end Brownfield.CP
