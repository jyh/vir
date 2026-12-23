/-
  STATUS-vir row 586 stage 3 (PREDICTIONS-SUDO-D6-SRC UR1): ONE generic rule SrcRS lacks, for a program whose data tests are
  NEGATED. T writes C's `while (*from)` as `ite (prim not [c])`, with c a `.m (.cmp …)` result on a loaded byte (a CONSTANT after
  substitution, whose Bool payload is a `decide` over the symbolic byte). The atom `.prim .not [.const c]` evaluates to a `bool` or
  to nothing, so it is in range, for EVERY constant c. `inR_not_const` proves this once, for a free c, so no payload is ever
  simplified (vstepRS/vstepRSB reach such a condition only through `hinr`, which is the bf-262/263 timeout class, or not at all).
  The stepper vstepRSN is vstepRSB with `srcR_iteB (inR_not_const _)` placed before the deciding rules: a negated data test is SPLIT,
  never decided. No program is named here; SrcRS is not edited.
-/
import Brownfield.S2B.SrcRS

namespace Brownfield.SRN
open VIRC VIRL1 VIRL2 Brownfield Brownfield.SR Brownfield.SRS

/-- A negated constant is in range, for every constant (the result is a `bool`, or there is none). -/
theorem inR_not_const (c : Const) : Atom.InR₂ (.prim .not [.const c] : Atom₂) := by
  refine ⟨⟨trivial, trivial⟩, fun v hv => ?_⟩
  cases c <;>
    simp [Atom.inR₂, Atom.eval, Atom.evalL, VIRL1.constsOf, S₂, pInterp, Const.toL1, L1.Prim.interp, Const.ofL1] at hv ⊢ <;>
    (subst hv; simp [Atom.inR₂])

/-- vstepRSB (SrcRS), with the negated-constant split second among the branch rules: after the constant split, before the deciding
    rules. A `.prim .not [.const c]` condition is split by `srcR_iteB (inR_not_const _)`; every other condition is treated as
    vstepRSB treats it (a constant split, a `.prim` guard decided from context). -/
macro "vstepRSN" : tactic => `(tactic| first
  | refine srcR_letRet rfl (inR_of_noPrim rfl) ?_
  | refine srcR_letRet rfl (by hinr [Atom.InR₂]) ?_
  | refine srcR_mop rfl rfl (inRL_of_noPrim rfl) ?_
  | refine srcR_mop rfl rfl (by hinr [Atom.InR₂]) ?_
  | refine srcR_iteB (inR_of_noPrim rfl) ?_ ?_
  | refine srcR_iteB (inR_not_const _) ?_ ?_
  | (refine srcR_ite_true rfl ?_ (by hinr [Atom.InR₂]) ?_; (simp [S₂, Const.toBool, Const.ofL1, Cmp.ap, Width.n, BitVec.ult, BitVec.ule] <;> vomega))
  | (refine srcR_ite_false rfl ?_ (by hinr [Atom.InR₂]) ?_; (simp [S₂, Const.toBool, Const.ofL1, Cmp.ap, Width.n, BitVec.ult, BitVec.ule] <;> vomega))
  | refine srcR_ldR (by assumption) (by assumption) rfl (inRL_of_noPrim rfl) (fun _ _ _ => ?_)
  | refine srcR_ldR (by assumption) (by assumption) rfl (by hinr [Atom.InR₂]) (fun _ _ _ => ?_)
  | refine srcR_ld rfl (inRL_of_noPrim rfl) (fun _ => ?_)
  | refine srcR_ld rfl (by hinr [Atom.InR₂]) (fun _ => ?_)
  | refine srcR_stR (by assumption) rfl (inRL_of_noPrim rfl) (fun _ _ => ?_)
  | refine srcR_stR (by assumption) rfl (by hinr [Atom.InR₂]) (fun _ _ => ?_)
  | fail "vstepRSN: no in-block rule applies")

syntax "vrunRSN " ident : tactic
macro_rules
  | `(tactic| vrunRSN $h) => `(tactic| ((try vnorm $h); repeat (any_goals (vstepRSN; try vnorm $h))))

end Brownfield.SRN

#print axioms Brownfield.SRN.inR_not_const
