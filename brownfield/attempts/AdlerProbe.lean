/-
  STATUS-vir row 530 (PREDICTIONS-ADLER-TRIPLE), PROBE bf-093, not a result: what `mopR rfl rfl` leaves in a goal when the values are
  symbolic `bits`, and which closer decides a `bits` branch. Two routes for a layer op's value: (R) `rfl` assigns it, as TLGreen's
  `mopR rfl` did for constants; (S) `simp` computes it, through `asBits_self`. AD1's chain fact and length are measured here too.
-/
import Brownfield.Stepper
import Brownfield.TLGreen
import Brownfield.TL_adler

namespace Brownfield
open VIRC VIRL1 VIRL2

def DlAP : Tm₂ := raiseT tl_adler_body
def FatAP : Atom₂ := .fix tunit tunit DlAP

theorem adP_chain : tl_adler_body = chain 0 (splitN 64 tl_adler_body).1 (splitN 64 tl_adler_body).2 := rfl
example : (splitN 64 tl_adler_body).1.length = 30 := rfl

theorem FatAP_subst (k : Nat) (v : Atom₂) : Atom.subst FatAP k v = FatAP :=
  Atom.subst_wfB FatAP v (n := 0) rfl (Nat.zero_le k)

def bv64P (x : BitVec 64) : Atom₂ := .const (.bits .w64 x)

/-- T's state for adler32_z: tag, then [adler, len, retval, adler.addr, len.addr, sum2, n, buf.addr's offset, buf's cap]. -/
def stAP (k : Nat) (a l rv ad la s2 : BitVec 64) (n : BitVec 32) (o b : Int) : Atom₂ :=
  .pair (.const (.int k)) (.pair (bv64P a) (.pair (bv64P l) (.pair (bv64P rv) (.pair (bv64P ad) (.pair (bv64P la)
    (.pair (bv64P s2) (.pair (.const (.bits .w32 n)) (.pair (.const (.int o)) (.pair (.const (.cap b)) (.const (.int 0)))))))))))

theorem goAP {P : Assn} {Q : Atom₂ → Assn} {a v : Atom₂} {b : Code} (t : Nat) (ha : Atom.eval a = some v)
    (hv : Atom.eval (.fst (Atom.subst v 0 FatAP)) = some (.const (.int t)))
    (hb : (splitN 64 tl_adler_body).1[t]? = some b)
    (h : Triple P (((raiseT b).subst 0 v).subst 0 FatAP) Q) : Triple P (.app FatAP a) Q :=
  enter t adP_chain ha hv hb h

theorem asBits_selfP (w : Width) (k : BitVec w.n) : Const.asBits w (.bits w k) = some k := by simp [Const.asBits]

/-- Route (R): block 0's four layer ops by `mopR rfl rfl`, then the goal at the branch is printed. -/
example (a l : BitVec 64) (b : Int) (L : Nat) (f : Int → Int) (Q : Atom₂ → Assn) (hl : l = 1#64) :
    Triple (RegionAt b L f) (.app FatAP (stAP 0 a l 0 0 0 0 0 0 b)) Q := by
  refine goAP 0 rfl rfl rfl ?_
  vnorm FatAP_subst
  refine mopR rfl rfl ?_; vnorm FatAP_subst
  refine mopR rfl rfl ?_; vnorm FatAP_subst
  refine mopR rfl rfl ?_; vnorm FatAP_subst
  refine mopR rfl rfl ?_; vnorm FatAP_subst
  trace_state
  refine ite_true_rule rfl ?_ ?_
  · simp [S₂, Const.toBool, Const.ofL1, Cmp.ap, hl]
  · trace_state
    exact sorry

/-- Route (S): the same ops, each value computed by `simp` through `asBits_selfP`. -/
example (a l : BitVec 64) (b : Int) (L : Nat) (f : Int → Int) (Q : Atom₂ → Assn) (hl : l = 1#64) :
    Triple (RegionAt b L f) (.app FatAP (stAP 0 a l 0 0 0 0 0 0 b)) Q := by
  refine goAP 0 rfl rfl rfl ?_
  vnorm FatAP_subst
  refine mopR rfl ?_ ?_
  · simp only [VIRL1.constsOf, Option.map_some, Option.bind_some, MOp.apply, asBits_selfP, Chk.ap]
    trace_state
    simp
  vnorm FatAP_subst
  trace_state
  exact sorry

end Brownfield
