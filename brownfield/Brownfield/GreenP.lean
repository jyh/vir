/-
  BROWNFIELD, STATUS-vir row 474 (uninitialised i8 cells): the green triple for T's POISONED term (`--poison`: buf's 16 cells are set
  to -1 after the alloc, and every i8 load is range-checked, faulting outside 0..255). Same contract and postcondition as `green`, and
  the proof is `green`'s, with three steps added: the 16 stores at entry, and a passing check after each of the loop's two loads. Both
  checks pass because the src cell is in 0..255 by the contract, and the buf cell was written from it one step before. So
  sum_copy reads no uninitialised cell, and the poisoned term carries that as a kernel fact: `greenP_nostick` (S1 never faults).
-/
import Brownfield.NoStick
import Brownfield.Temporal
import Brownfield.T_sum_copy_P

namespace Brownfield
open VIRC VIRL1 VIRL2

def eSumP (p n : Int) : Tm₂ := raiseT (t_sumcopyP p n)
theorem lift_sumP (p n : Int) : lowerT (eSumP p n) = t_sumcopyP p n := rfl
theorem frag_sumP (p n : Int) : Fragment.ok (eSumP p n) = true := rfl
def DlP : Tm₂ := raiseT t_sumcopyP_body
def FatP : Atom₂ := .fix tunit tunit DlP

/-- `FatP` is closed, so every substitution leaves it fixed (the 16 poison stores would otherwise stack 16 `Atom.subst`s on it). -/
theorem FatP_subst (k : Nat) (v : Atom₂) : Atom.subst FatP k v = FatP :=
  Atom.subst_wfB FatP v (n := 0) rfl (Nat.zero_le k)

/-- `stR`, with the region's contents generalized after the store (the 16 poison stores leave no nested `Function.update` chain). -/
theorem stR' {pb : Int} {n : Nat} {g : Int → Int} {A : Assn} {as : List Atom₂} {τ : Ty₂} {e : Tm₂} {Q : Atom₂ → Assn}
    {j w : Int} (hvs : Atom.evalL as = some [.const (.cap pb), .const (.int j), .const (.int w)]) (hj : 0 ≤ j ∧ j < n)
    (hk : ∀ g' : Int → Int, Triple (A ∗ RegionAt pb n g') (e.subst 0 (.const (.cap pb))) Q) :
    Triple (A ∗ RegionAt pb n g) (.letOp .store as τ e) Q :=
  stR hvs hj (hk _)

theorem app_fix_ruleP {P : Assn} {a v : Atom₂} {Q : Atom₂ → Assn} (hv : Atom.eval a = some v)
    (h : Triple P ((DlP.subst 0 v).subst 0 FatP) Q) : Triple P (.app FatP a) Q :=
  pure_step_rule (.appFix (τ₁ := tunit) (τ₂ := tunit) (e := DlP) rfl hv)
    (det_app (.appFix (τ₁ := tunit) (τ₂ := tunit) (e := DlP) rfl hv)) h

theorem eSumP_app (p n : Int) : eSumP p n = .app FatP (.pair (.const (.int 0)) (.pair (.const (.int n)) (.pair (.const (.int 0))
    (.pair (.const (.int 0)) (.pair (.const (.int 0)) (.pair (.const (.cap p)) (.pair (.const (.int 0)) (.const (.int 0))))))))) := rfl


set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem loopP (p pb n0 m : Int) (L : Nat) (f : Int → Int) (hmL : m ≤ L) (hm16 : m ≤ 16)
    (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 255) :
    ∀ (k : Nat) (i s : Int) (g : Int → Int), k = (m - i).toNat → 0 ≤ i → (i ≤ m ∨ i = 0) →
      s = sumTo f p i → 0 ≤ s → s ≤ 255 * i →
      Triple (RegionAt p L f ∗ RegionAt pb 16 g) ((DlP.subst 0 (stA 3 n0 m s i p pb)).subst 0 FatP) (Post p L f m) := by
  intro k
  induction k with
  | zero =>
    intro i s g hk hi0 him hs hs0 hs1
    have hge : ¬ i < m := by omega
    simp only [DlP, t_sumcopyP_body, raiseT, raiseA, raiseL, Tm.subst, Atom.subst, Atom.substL, ↓reduceIte,
      Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff]
    refine ite_false_rule rfl (by decide) ?_
    refine ite_false_rule rfl (by decide) ?_
    refine ite_false_rule rfl (by decide) ?_
    refine ite_true_rule rfl (by decide) ?_
    refine ite_false_rule rfl (by simp [S₂, Const.toBool, Const.ofL1, stA, hge]) ?_
    refine app_fix_ruleP (v := stA 6 n0 m s i p pb) rfl ?_
    simp only [DlP, t_sumcopyP_body, raiseT, raiseA, raiseL, Tm.subst, Atom.subst, Atom.substL, ↓reduceIte,
      Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff]
    refine ite_false_rule rfl (by decide) ?_
    refine ite_false_rule rfl (by decide) ?_
    refine ite_false_rule rfl (by decide) ?_
    refine ite_false_rule rfl (by decide) ?_
    refine ite_false_rule rfl (by decide) ?_
    refine ite_false_rule rfl (by decide) ?_
    refine ite_true_rule rfl (by decide) ?_
    refine freeR rfl ?_
    simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff]
    refine ret_rule' rfl (fun σ hσ => ⟨?_, hσ⟩)
    have hnat : i.toNat = m.toNat := by omega
    simp only [hs, sumTo, hnat]
  | succ k ih =>
    intro i s g hk hi0 him hs hs0 hs1
    have hlt : i < m := by omega
    have hfi := hf (p + (0 + i))
    have hfi' := hf (p + i)
    simp only [DlP, t_sumcopyP_body, raiseT, raiseA, raiseL, Tm.subst, Atom.subst, Atom.substL, ↓reduceIte,
      Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff]
    refine ite_false_rule rfl (by decide) ?_
    refine ite_false_rule rfl (by decide) ?_
    refine ite_false_rule rfl (by decide) ?_
    refine ite_true_rule rfl (by decide) ?_
    refine ite_true_rule rfl (by simp [S₂, Const.toBool, Const.ofL1, stA, hlt]) ?_
    refine app_fix_ruleP (v := stA 4 n0 m s i p pb) rfl ?_
    simp only [DlP, t_sumcopyP_body, raiseT, raiseA, raiseL, Tm.subst, Atom.subst, Atom.substL, ↓reduceIte,
      Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff]
    refine ite_false_rule rfl (by decide) ?_
    refine ite_false_rule rfl (by decide) ?_
    refine ite_false_rule rfl (by decide) ?_
    refine ite_false_rule rfl (by decide) ?_
    refine ite_true_rule rfl (by decide) ?_
    -- for.body: %5 = src[0+i]; buf[0+i] := %5; %8 = buf[0+i]; %add = s + %8 (nsw); s := %add
    refine ldL (j := 0 + i) rfl ⟨by omega, by omega⟩ ?_
    simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff]
    refine ite_true_rule rfl (by simp [S₂, Const.toBool, Const.ofL1] <;> omega) ?_   -- POISON: the range check on the loaded i8
    refine stR (j := 0 + i) (w := f (p + (0 + i))) rfl ⟨by omega, by omega⟩ ?_
    simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff]
    refine ldR (j := 0 + i) rfl ⟨by omega, by omega⟩ ?_
    simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff,
      Function.update_self]
    refine ite_true_rule rfl (by simp [S₂, Const.toBool, Const.ofL1] <;> omega) ?_   -- POISON: the range check on the loaded i8
    refine letRet_rule (v := .const (.int (s + f (p + (0 + i))))) rfl ?_
    simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff]
    refine ite_true_rule rfl (by simp [S₂, Const.toBool, Const.ofL1] <;> omega) ?_
    refine app_fix_ruleP (v := stA 5 n0 m (s + f (p + (0 + i))) i p pb) rfl ?_
    simp only [DlP, t_sumcopyP_body, raiseT, raiseA, raiseL, Tm.subst, Atom.subst, Atom.substL, ↓reduceIte,
      Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff]
    refine ite_false_rule rfl (by decide) ?_
    refine ite_false_rule rfl (by decide) ?_
    refine ite_false_rule rfl (by decide) ?_
    refine ite_false_rule rfl (by decide) ?_
    refine ite_false_rule rfl (by decide) ?_
    refine ite_true_rule rfl (by decide) ?_
    -- for.inc: %inc = i + 1 (nsw); i := %inc
    refine letRet_rule (v := .const (.int (i + 1))) rfl ?_
    simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff]
    refine ite_true_rule rfl (by simp [S₂, Const.toBool, Const.ofL1] <;> omega) ?_
    refine app_fix_ruleP (v := stA 3 n0 m (s + f (p + (0 + i))) (i + 1) p pb) rfl ?_
    have hs' : s + f (p + (0 + i)) = sumTo f p (i + 1) := by rw [sumTo_succ f p i hi0, hs, zero_add]
    exact ih (i + 1) (s + f (p + (0 + i))) (Function.update g (pb + (0 + i)) (f (p + (0 + i)))) (by omega) (by omega)
      (by omega) hs' (by omega) (by omega)

/-! BF5: the whole program, from the entry block. -/

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 20000 in
theorem greenP (p n : Int) (L : Nat) (f : Int → Int) (hL : min n 16 ≤ L) (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 255) :
    Triple (RegionAt p L f) (eSumP p n) (Post p L f (min n 16)) := by
  rw [eSumP_app]
  refine app_fix_ruleP rfl ?_
  simp only [DlP, t_sumcopyP_body, raiseT, raiseA, raiseL, Tm.subst, Atom.subst, Atom.substL, ↓reduceIte,
    Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff]
  refine ite_true_rule rfl (by decide) ?_
  -- entry: buf := alloc 16; if 16 < n then if.then else if.end
  refine allocL (fun pb => ?_)
  simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff]
  -- POISON: buf's 16 cells are set to -1 after the alloc
  iterate 16
    refine stR' rfl ⟨by omega, by omega⟩ (fun _ => ?_)
  simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff,
    FatP_subst]
  by_cases hn : 16 < n
  · refine ite_true_rule rfl (by simp [S₂, Const.toBool, Const.ofL1, hn]) ?_
    refine app_fix_ruleP (v := stA 1 n n 0 0 p pb) rfl ?_
    simp only [DlP, t_sumcopyP_body, raiseT, raiseA, raiseL, Tm.subst, Atom.subst, Atom.substL, ↓reduceIte,
      Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff]
    refine ite_false_rule rfl (by decide) ?_
    refine ite_true_rule rfl (by decide) ?_
    refine app_fix_ruleP (v := stA 2 n 16 0 0 p pb) rfl ?_
    simp only [DlP, t_sumcopyP_body, raiseT, raiseA, raiseL, Tm.subst, Atom.subst, Atom.substL, ↓reduceIte,
      Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff]
    refine ite_false_rule rfl (by decide) ?_
    refine ite_false_rule rfl (by decide) ?_
    refine ite_true_rule rfl (by decide) ?_
    refine app_fix_ruleP (v := stA 3 n 16 0 0 p pb) rfl ?_
    have hm : min n 16 = 16 := by omega
    rw [hm]
    exact loopP p pb n 16 L f (by omega) le_rfl hf _ 0 0 _ rfl le_rfl (Or.inr rfl) (sumTo_zero f p).symm le_rfl (by omega)
  · refine ite_false_rule rfl (by simp [S₂, Const.toBool, Const.ofL1, hn]) ?_
    refine app_fix_ruleP (v := stA 2 n n 0 0 p pb) rfl ?_
    simp only [DlP, t_sumcopyP_body, raiseT, raiseA, raiseL, Tm.subst, Atom.subst, Atom.substL, ↓reduceIte,
      Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff]
    refine ite_false_rule rfl (by decide) ?_
    refine ite_false_rule rfl (by decide) ?_
    refine ite_true_rule rfl (by decide) ?_
    refine app_fix_ruleP (v := stA 3 n n 0 0 p pb) rfl ?_
    have hm : min n 16 = n := by omega
    rw [hm]
    exact loopP p pb n n L f (by omega) (by omega) hf _ 0 0 _ rfl le_rfl (Or.inr rfl) (sumTo_zero f p).symm le_rfl (by omega)

/-- BF5, carried to S1 by `s1_refines` (partial correctness, as `Triple` is): from any store whose `src` part meets the contract,
  with any disjoint frame, every FINISHING L2 run of the lifted program is matched by an S1 run of T's own term to `done` with
  the clamped sum, ending in the same store. Termination is not part of `Triple`, so it is not claimed here. -/
theorem greenP_s1 (p n : Int) (L : Nat) (f : Int → Int) (hL : min n 16 ≤ L) (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 255)
    (σ σf : Store) (hσ : RegionAt p L f σ) (hd : Store.Disj σ σf) (hwf : Store.WF (σ ⊎ σf))
    (a : Atom₂) (σ' : Store) (hrun : Steps₂ (eSumP p n, σ ⊎ σf) (.ret a, σ')) :
    ∃ k, IRN k (.run (t_sumcopyP p n) [] [], σ ⊎ σf) (.done (.const (.int (sumTo f p (min n 16)))), σ') := by
  obtain ⟨-, hpost⟩ := greenP p n L f hL hf σ σf hσ hd hwf
  obtain ⟨v, σq, hv, -, -, -, hq⟩ := hpost a σ' hrun
  obtain ⟨-, hret, -, -⟩ := s1_refines (eSumP p n) (frag_sumP p n) (σ ⊎ σf)
  obtain ⟨k, hk⟩ := hret a σ' v hrun hv
  rw [hq.1] at hk
  exact ⟨k, by simpa [lift_sumP, valOf] using hk⟩

/-- Row 473: under `green`'s contract, in any frame, the S1 run of T's term for sum_copy never reaches a stuck state other than `done`. -/
theorem greenP_nostick (p n : Int) (L : Nat) (f : Int → Int) (hL : min n 16 ≤ L) (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 255)
    (σ σf : Store) (hσ : RegionAt p L f σ) (hd : Store.Disj σ σf) (hwf : Store.WF (σ ⊎ σf)) :
    ∀ k t, IRN k (.run (t_sumcopyP p n) [] [], σ ⊎ σf) t → stepIR t = none → ∃ v σ', t = (.done v, σ') := by
  obtain ⟨hsafe, hpost⟩ := greenP p n L f hL hf σ σf hσ hd hwf
  have h := s1_nostick (eSumP p n) (frag_sumP p n) (σ ⊎ σf) hsafe
    (fun a σ' hs => let ⟨v, _, hv, _⟩ := hpost a σ' hs; ⟨v, hv⟩)
  rw [lift_sumP] at h
  exact h

/-- The poisoned term keeps the temporal check (every free last), for every argument. -/
theorem ft_sumP (p n : Int) : Tm.ft (eSumP p n) = true := rfl

end Brownfield

#print axioms Brownfield.ft_sumP
#print axioms Brownfield.greenP
#print axioms Brownfield.greenP_s1
#print axioms Brownfield.greenP_nostick
