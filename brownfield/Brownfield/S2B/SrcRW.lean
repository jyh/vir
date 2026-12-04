/-
  STATUS-vir row 722 cares_count stage 3 (PREDICTIONS-CARES-COUNT-SRC KR1): ONE generic rule SrcR lacks, for a layer operator
  whose result is a WORD and which may FAIL (a §3 checked op such as `chk addNsw`). `srcR_mop` steps an op only when its answer
  computes (`… = some c` by `rfl`), and a checked add of a SYMBOLIC word does not: whether it overflows depends on the word.
  `srcR_mopW` needs no answer. If the op fails, the configuration has no step, and a stuck configuration is in range when its
  head is. If it answers, the answer has the op's result type `bits w` (`MOp.apply_ty`), so the continuation is proved for EVERY
  word. The value is erased, as `srcR_mopB` erases it, without `srcR_mopB`'s success premise or its policy. No program is named
  here; SrcR, SrcRS and SrcRN are not edited.
-/
import Brownfield.S2B.SrcRN
import VIRL2.ModIntFacts

namespace Brownfield.SRW
open VIRC VIRL1 VIRL2 Brownfield Brownfield.SR

/-- A layer operator with a `bits w` result, which may fail: in range when its arguments are and when the continuation is in
    range at EVERY word. A failure is a configuration with no step. -/
theorem srcR_mopW {q : MOp} {as : List Atom₂} {τ : Ty₂} {e : Tm₂} {σ : Store} {vs : List Atom₂} {w : Width}
    (hvs : Atom.evalL as = some vs) (hres : q.res = .bits w) (hh : Atom.InRL₂ as)
    (h : ∀ y : BitVec w.n, SrcInRange (e.subst 0 (.const (.bits w y)), σ)) :
    SrcInRange (.letOp (.m q) as τ e, σ) := by
  intro S hS
  cases hS with
  | refl => exact hh
  | step h₁ h₂ =>
    cases h₁ with
    | pure h' => cases h'
    | op hvs' hop =>
      rw [hvs] at hvs'; cases hvs'
      simp only [opStep, Option.map_eq_some_iff, Prod.mk.injEq] at hop
      obtain ⟨c, hc, rfl, rfl⟩ := hop
      obtain ⟨cs, -, hq⟩ := Option.bind_eq_some_iff.mp hc
      obtain ⟨y, rfl⟩ := Const.asBits_of_ty ((MOp.apply_ty hq).trans hres)
      exact h y S h₂

/-- CONTROL (the case the rule exists for): at the word 2³¹ − 1 a checked i32 add of 1 FAILS, so no `srcR_mop` step exists. -/
theorem ctl_add_fails :
    (MOp.chk .addNsw .w32).apply [.bits .w32 (BitVec.ofNat 32 2147483647), .bits .w32 (BitVec.ofNat Width.w32.n 1)] = none := by
  decide

/-- CONTROL: that stuck configuration is in range, by `srcR_mopW` (its continuation proved at every word). -/
example (σ : Store) :
    SrcInRange (.letOp (.m (.chk .addNsw .w32))
      [.const (.bits .w32 (BitVec.ofNat 32 2147483647)), .const (.bits .w32 (BitVec.ofNat Width.w32.n 1))] tunit
      (.ret (.var 0)), σ) :=
  srcR_mopW rfl rfl (inRL_of_noPrim rfl) (fun _ => srcR_ret (inR_of_noPrim rfl))

end Brownfield.SRW

#print axioms Brownfield.SRW.srcR_mopW
#print axioms Brownfield.SRW.ctl_add_fails
