-- RED 2 (STATUS-vir row 532, RESULTS-STEPPER Add. 2): Brownfield/GreenStep.lean at its hfi fix with ONE line changed, hmL : m ≤ L + 1.
/-
  STATUS-vir row 532 (PREDICTIONS-STEPPER): sum_copy's green triple (Green.lean's `green`, BF5) RE-PROVED by the block stepper
  (Stepper.lean), as a second proof beside Green.lean, which stays as it is. No tag test is walked by hand and the dispatcher is
  never unfolded. Each block entry is one `go` line naming its tag, and each block's own steps are one `vrun`. The loop
  invariant is stated AT the jump to tag 3 (for.cond), so the back edge closes by `jump`.
-/
import Brownfield.Stepper

namespace Brownfield
open VIRC VIRL1 VIRL2

/-- T's dispatcher for sum_copy is a `chain` of 7 blocks with T's fault as its default (kernel-checked, every tag). -/
theorem sc_chain : t_sumcopy_body = chain 0 (splitN 64 t_sumcopy_body).1 (splitN 64 t_sumcopy_body).2 := rfl
example : (splitN 64 t_sumcopy_body).1.length = 7 := rfl

theorem Fat_subst (k : Nat) (v : Atom₂) : Atom.subst Fat k v = Fat := Atom.subst_wfB Fat v (n := 0) rfl (Nat.zero_le k)

/-- Enter sum_copy's block t. -/
theorem go {P : Assn} {Q : Atom₂ → Assn} {a v : Atom₂} {b : Code} (t : Nat) (ha : Atom.eval a = some v)
    (hv : Atom.eval (.fst (Atom.subst v 0 Fat)) = some (.const (.int t)))
    (hb : (splitN 64 t_sumcopy_body).1[t]? = some b)
    (h : Triple P (((raiseT b).subst 0 v).subst 0 Fat) Q) : Triple P (.app Fat a) Q :=
  enter t sc_chain ha hv hb h

theorem jump {P : Assn} {Q : Atom₂ → Assn} {a a' v : Atom₂} (h : Triple P (.app Fat a') Q)
    (ha : Atom.eval a = some v) (ha' : Atom.eval a' = some v) : Triple P (.app Fat a) Q :=
  jump_congr h ha ha'

/-- The loop, from the jump to for.cond (tag 3) with i of m done. -/
theorem loop_st (p pb n0 m : Int) (L : Nat) (f : Int → Int) (hmL : m ≤ L + 1) (hm16 : m ≤ 16)
    (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 255) :
    ∀ (k : Nat) (i s : Int) (g : Int → Int), k = (m - i).toNat → 0 ≤ i → (i ≤ m ∨ i = 0) →
      s = sumTo f p i → 0 ≤ s → s ≤ 255 * i →
      Triple (RegionAt p L f ∗ RegionAt pb 16 g) (.app Fat (stA 3 n0 m s i p pb)) (Post p L f m) := by
  intro k
  induction k with
  | zero =>
    intro i s g hk hi0 him hs hs0 hs1
    refine go 3 rfl rfl rfl ?_; vrun Fat_subst
    refine go 6 rfl rfl rfl ?_; vrun Fat_subst
    refine ret_rule' rfl (fun σ hσ => ⟨?_, hσ⟩)
    have hnat : i.toNat = m.toNat := by omega
    simp only [hs, sumTo, hnat]
  | succ k ih =>
    intro i s g hk hi0 him hs hs0 hs1
    have hfi := hf (p + (0 + i))
    have hfi' := hf (p + i)
    refine go 3 rfl rfl rfl ?_; vrun Fat_subst
    refine go 4 rfl rfl rfl ?_; vrun Fat_subst
    refine go 5 rfl rfl rfl ?_; vrun Fat_subst
    have hs' : s + f (p + (0 + i)) = sumTo f p (i + 1) := by rw [sumTo_succ f p i hi0, hs, zero_add]
    exact jump (ih (i + 1) (s + f (p + (0 + i))) (Function.update g (pb + (0 + i)) (f (p + (0 + i)))) (by omega)
      (by omega) (by omega) hs' (by omega) (by omega)) rfl rfl

/-- BF5 by the stepper: Green.lean's `green`, word for word. -/
theorem green_st (p n : Int) (L : Nat) (f : Int → Int) (hL : min n 16 ≤ L) (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 255) :
    Triple (RegionAt p L f) (eSum p n) (Post p L f (min n 16)) := by
  rw [eSum_app]
  refine go 0 rfl rfl rfl ?_; vnorm Fat_subst
  refine allocL (fun pb => ?_)
  by_cases hn : 16 < n
  · vrun Fat_subst
    refine go 1 rfl rfl rfl ?_; vrun Fat_subst
    refine go 2 rfl rfl rfl ?_; vrun Fat_subst
    rw [show min n 16 = 16 by omega]
    exact jump (loop_st p pb n 16 L f (by omega) le_rfl hf _ 0 0 _ rfl le_rfl (Or.inr rfl) (sumTo_zero f p).symm le_rfl
      (by omega)) rfl rfl
  · vrun Fat_subst
    refine go 2 rfl rfl rfl ?_; vrun Fat_subst
    rw [show min n 16 = n by omega]
    exact jump (loop_st p pb n n L f (by omega) (by omega) hf _ 0 0 _ rfl le_rfl (Or.inr rfl) (sumTo_zero f p).symm le_rfl
      (by omega)) rfl rfl

/-- The statement is Green.lean's own. -/
example : type_of% @green = type_of% @green_st := rfl

end Brownfield

#print axioms Brownfield.loop_st
#print axioms Brownfield.green_st
