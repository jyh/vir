/-
  STATUS-vir row 534 stage 1 (PREDICTIONS-ADLER-VALUE-1 VA2): the stepper for a VALUE postcondition. GENERIC: no program is named.
  `ite_both` (Stepper) proves a branch from two arms that are each proved WITHOUT the condition, which is enough for safety but
  cannot carry a value. `ite_cases` hands each arm the branch's Boolean. `vstepV`/`vrunV` are vstep/vrun without `ite_both`, so a
  run STOPS at a branch its context cannot decide, and the proof splits it with `ite_cases`. Value obligations close by `omega`
  over `toNat` facts (no `bv_decide`, whose proofs ride `Lean.ofReduceBool`).
-/
import Brownfield.Stepper

namespace Brownfield
open VIRC VIRL1 VIRL2

/-- A branch on a value, where each arm receives the branch's Boolean. -/
theorem ite_cases {P : Assn} {a : Atom₂} {e₁ e₂ : Tm₂} {Q : Atom₂ → Assn} {c : Const} {β : Bool}
    (ha : Atom.eval a = some (.const c)) (hb : S₂.toBool c = some β) (h₁ : β = true → Triple P e₁ Q)
    (h₂ : β = false → Triple P e₂ Q) : Triple P (.ite a e₁ e₂) Q := by
  cases β with
  | true => exact ite_true_rule ha hb (h₁ rfl)
  | false => exact ite_false_rule ha hb (h₂ rfl)

/-- The low 16 bits, read by `toNat`. -/
theorem toNat_lo16 (x : BitVec 64) : (x &&& 65535#64).toNat = x.toNat % 65536 := by
  have h := Nat.and_two_pow_sub_one_eq_mod x.toNat 16
  simp only [Nat.reducePow, Nat.reduceSub] at h
  rw [BitVec.toNat_and, BitVec.toNat_ofNat]
  simpa using h

/-- The next 16 bits, read by `toNat`. -/
theorem toNat_hi16 (x : BitVec 64) : ((x >>> 16) &&& 65535#64).toNat = x.toNat / 65536 % 65536 := by
  rw [toNat_lo16, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  all_goals simp only [Nat.reducePow]

/-- Two 16-bit halves packed by `x ||| y <<< 16` are `y · 65536 + x`. -/
theorem pack16 (x y : BitVec 64) (hx : x.toNat < 65536) (hy : y.toNat < 65536) :
    x ||| y <<< 16 = BitVec.ofNat 64 (y.toNat * 65536 + x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  have hx' : x.toNat < 2 ^ 16 := by simp only [Nat.reducePow]; omega
  have hor : x.toNat ||| y.toNat <<< 16 = y.toNat * 65536 + x.toNat := by
    rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt hx', Nat.shiftLeft_eq]
    all_goals simp only [Nat.reducePow]
  have hy' : y.toNat <<< 16 < 2 ^ 64 := by rw [Nat.shiftLeft_eq]; simp only [Nat.reducePow]; omega
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hy', hor]
  symm; apply Nat.mod_eq_of_lt; simp only [Nat.reducePow]; omega

/-- vstep without `ite_both`: it FAILS at a branch the context cannot decide. -/
macro "vstepV" : tactic => `(tactic| first
  | refine letRet_rule rfl ?_
  | refine mopR rfl rfl ?_
  | (refine ite_true_rule rfl ?_ ?_; (simp [S₂, Const.toBool, Const.ofL1, Cmp.ap, Width.n, BitVec.ult, BitVec.ule] <;> vomega))
  | (refine ite_false_rule rfl ?_ ?_; (simp [S₂, Const.toBool, Const.ofL1, Cmp.ap, Width.n, BitVec.ult, BitVec.ule] <;> vomega))
  | (refine ld1 rfl ⟨?_, ?_⟩ ?_; omega; omega)
  | (refine ldL rfl ⟨?_, ?_⟩ ?_; omega; omega)
  | (refine ldR rfl ⟨?_, ?_⟩ ?_; omega; omega)
  | (refine stR rfl ⟨?_, ?_⟩ ?_; omega; omega)
  | refine freeR rfl ?_
  | fail "vstepV: no in-block rule applies")

syntax "vrunV " ident : tactic
macro_rules
  | `(tactic| vrunV $h) => `(tactic| ((try vnorm $h); repeat (any_goals (vstepV; try vnorm $h))))

/-- An add that does not wrap, read by `toNat`. A value obligation is first `show`n at `BitVec 64`: the stepped values have
  type `BitVec Width.w64.n`, and a `toNat` lemma does not match through `Width.n` at reducible transparency (bf-105). -/
theorem toNat_add64 (x y : BitVec 64) (h : x.toNat + y.toNat < 18446744073709551616) : (x + y).toNat = x.toNat + y.toNat := by
  rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt h

/-- A byte zero-extended and added (`x + zext z`), read by `toNat`. -/
theorem toNat_add_zext8 (x : BitVec 64) (z : BitVec 8) (hx : x.toNat < 65536) :
    (x + BitVec.setWidth 64 z).toNat = x.toNat + z.toNat := by
  have hz := z.isLt
  rw [BitVec.toNat_add, BitVec.toNat_setWidth]
  simp only [Nat.reducePow] at hz ⊢; omega

/-- The same with a loop-sized bound (row 534 stage 2). -/
theorem toNat_add_zext8w (x : BitVec 64) (z : BitVec 8) (hx : x.toNat < 4294967296) :
    (x + BitVec.setWidth 64 z).toNat = x.toNat + z.toNat := by
  have hz := z.isLt
  rw [BitVec.toNat_add, BitVec.toNat_setWidth]
  simp only [Nat.reducePow] at hz ⊢; omega

end Brownfield

#print axioms Brownfield.ite_cases
#print axioms Brownfield.toNat_hi16
#print axioms Brownfield.pack16
#print axioms Brownfield.toNat_add64
#print axioms Brownfield.toNat_add_zext8
