/-
  BROWNFIELD spike, BF5 (seat brief §6): the green triple at L2 for `sum_copy`, under the contract "`src` is a live region of length
  L ≥ min(n, 16) whose cells are in 0..255, and n is any i32". The conclusion: no fault, the result is the sum of the first
  max(min(n, 16), 0) cells, and the store is `src`'s region unchanged (`buf` is freed). It is carried to S1 by `s1_refines`
  (Lift.lean: `compileS1 (eSum p n) = some (t_sumcopy p n)`).
  Method: OBJECT-L2 §5's rules in sequence (`letOp_rule` with `load_at`/`store_at`/`free_at`/`alloc_axiom` under `op_frame`;
  `pure_step_rule` for each pure step; `ret_rule'` at the exit). The loop is T's dispatcher re-entered at tag 3, proved by induction
  on the remaining trip count, because L2's logic has no recursion rule. `det_ite`, `det_letRet`, `ite_true_rule`,
  `ite_false_rule` and `letRet_rule` are copied from l3/VIRL3/RouterTriple.lean, the same repository and the same author, so that
  this project does not depend on l3. `det_app` and `app_fix_rule` are new here.
-/
import Brownfield.Lift
import VIRC.S1

namespace Brownfield
open VIRC VIRL1 VIRL2

theorem det_ite {a : Atom₂} {e₁ e₂ e' : Tm₂} (hs : Step (.ite a e₁ e₂) e') :
    ∀ σ c, Step₂ (.ite a e₁ e₂, σ) c → c = (e', σ) := by
  intro σ c h; cases h with | pure h' => rw [← determinism hs h']

theorem det_app {a₁ a₂ : Atom₂} {e' : Tm₂} (hs : Step (.app a₁ a₂) e') :
    ∀ σ c, Step₂ (.app a₁ a₂, σ) c → c = (e', σ) := by
  intro σ c h; cases h with | pure h' => rw [← determinism hs h']

theorem det_letRet {τ : Ty₂} {a : Atom₂} {e₂ e' : Tm₂} (hs : Step (.letE τ (.ret a) e₂) e') :
    ∀ σ c, Step₂ (.letE τ (.ret a) e₂, σ) c → c = (e', σ) := by
  intro σ c h; cases h with
  | pure h' => rw [← determinism hs h']
  | letStep h' => exact (step₂_ret_none h').elim

theorem ite_true_rule {P : Assn} {a : Atom₂} {e₁ e₂ : Tm₂} {Q : Atom₂ → Assn} {c : Const}
    (ha : Atom.eval a = some (.const c)) (hb : S₂.toBool c = some true) (h : Triple P e₁ Q) : Triple P (.ite a e₁ e₂) Q :=
  pure_step_rule (.iteT ha hb) (det_ite (.iteT ha hb)) h

theorem ite_false_rule {P : Assn} {a : Atom₂} {e₁ e₂ : Tm₂} {Q : Atom₂ → Assn} {c : Const}
    (ha : Atom.eval a = some (.const c)) (hb : S₂.toBool c = some false) (h : Triple P e₂ Q) : Triple P (.ite a e₁ e₂) Q :=
  pure_step_rule (.iteF ha hb) (det_ite (.iteF ha hb)) h

theorem letRet_rule {P : Assn} {τ : Ty₂} {a v : Atom₂} {e₂ : Tm₂} {Q : Atom₂ → Assn}
    (ha : Atom.eval a = some v) (h : Triple P (e₂.subst 0 v) Q) : Triple P (.letE τ (.ret a) e₂) Q :=
  pure_step_rule (.letRet ha) (det_letRet (.letRet ha)) h

/-- The dispatcher, lifted, and its fix atom (kept folded while stepping). -/
def Dl : Tm₂ := raiseT t_sumcopy_body
def Fat : Atom₂ := .fix tunit tunit Dl

theorem app_fix_rule {P : Assn} {a v : Atom₂} {Q : Atom₂ → Assn} (hv : Atom.eval a = some v)
    (h : Triple P ((Dl.subst 0 v).subst 0 Fat) Q) : Triple P (.app Fat a) Q :=
  pure_step_rule (.appFix (τ₁ := tunit) (τ₂ := tunit) (e := Dl) rfl hv)
    (det_app (.appFix (τ₁ := tunit) (τ₂ := tunit) (e := Dl) rfl hv)) h

/-- The dispatcher's argument: tag k, then T's layout [n, n.addr, s, i, src cap, buf cap], then the tuple's tail. -/
def stA (k n0 m s i p pb : Int) : Atom₂ :=
  .pair (.const (.int k)) (.pair (.const (.int n0)) (.pair (.const (.int m)) (.pair (.const (.int s)) (.pair (.const (.int i))
    (.pair (.const (.cap p)) (.pair (.const (.cap pb)) (.const (.int 0))))))))

theorem eSum_app (p n : Int) : eSum p n = .app Fat (.pair (.const (.int 0)) (.pair (.const (.int n)) (.pair (.const (.int 0))
    (.pair (.const (.int 0)) (.pair (.const (.int 0)) (.pair (.const (.cap p)) (.pair (.const (.int 0)) (.const (.int 0))))))))) := rfl

/-! One operation on the LEFT or the RIGHT region of a two-region precondition. -/

theorem ldL {p : Int} {n : Nat} {f : Int → Int} {R : Assn} {as : List Atom₂} {τ : Ty₂} {e : Tm₂} {Q : Atom₂ → Assn} {j : Int}
    (hvs : Atom.evalL as = some [.const (.cap p), .const (.int j)]) (hj : 0 ≤ j ∧ j < n)
    (hk : Triple (RegionAt p n f ∗ R) (e.subst 0 (.const (.int (f (p + j))))) Q) :
    Triple (RegionAt p n f ∗ R) (.letOp .load as τ e) Q :=
  letOp_rule hvs (op_frame R (load_at p n f j hj))
    (fun _ => pre_conseq (fun _ h => sep_pure_left h) (pre_pure (fun hv => by subst hv; exact hk)))

theorem ldR {pb : Int} {n : Nat} {g : Int → Int} {A : Assn} {as : List Atom₂} {τ : Ty₂} {e : Tm₂} {Q : Atom₂ → Assn} {j : Int}
    (hvs : Atom.evalL as = some [.const (.cap pb), .const (.int j)]) (hj : 0 ≤ j ∧ j < n)
    (hk : Triple (A ∗ RegionAt pb n g) (e.subst 0 (.const (.int (g (pb + j))))) Q) :
    Triple (A ∗ RegionAt pb n g) (.letOp .load as τ e) Q :=
  pre_conseq (fun _ h => sep_comm h) <|
    letOp_rule hvs (op_frame A (load_at pb n g j hj))
      (fun _ => pre_conseq (fun _ h => sep_pure_left h)
        (pre_pure (fun hv => by subst hv; exact pre_conseq (fun _ h => sep_comm h) hk)))

theorem stR {pb : Int} {n : Nat} {g : Int → Int} {A : Assn} {as : List Atom₂} {τ : Ty₂} {e : Tm₂} {Q : Atom₂ → Assn}
    {j w : Int} (hvs : Atom.evalL as = some [.const (.cap pb), .const (.int j), .const (.int w)]) (hj : 0 ≤ j ∧ j < n)
    (hk : Triple (A ∗ RegionAt pb n (Function.update g (pb + j) w)) (e.subst 0 (.const (.cap pb))) Q) :
    Triple (A ∗ RegionAt pb n g) (.letOp .store as τ e) Q :=
  pre_conseq (fun _ h => sep_comm h) <|
    letOp_rule hvs (op_frame A (store_at pb n g j w hj))
      (fun _ => pre_conseq (fun _ h => sep_pure_left h)
        (pre_pure (fun hc => by subst hc; exact pre_conseq (fun _ h => sep_comm h) hk)))

theorem freeR {pb : Int} {n : Nat} {g : Int → Int} {A : Assn} {as : List Atom₂} {τ : Ty₂} {e : Tm₂} {Q : Atom₂ → Assn}
    (hvs : Atom.evalL as = some [.const (.cap pb)]) (hk : Triple A (e.subst 0 (.const .unit)) Q) :
    Triple (A ∗ RegionAt pb n g) (.letOp .free as τ e) Q :=
  pre_conseq (fun _ h => sep_comm h) <|
    letOp_rule hvs (op_frame A (free_at pb n g))
      (fun _ => pre_conseq (fun _ h => ⟨(sep_pure_left h).1, sep_emp_inv (sep_pure_left h).2⟩)
        (pre_pure (fun hv => by subst hv; exact hk)))

theorem allocL {R : Assn} {τ : Ty₂} {e : Tm₂} {Q : Atom₂ → Assn}
    (hk : ∀ pb : Int, Triple (R ∗ RegionAt pb 16 (fun _ => 0)) (e.subst 0 (.const (.cap pb))) Q) :
    Triple R (.letOp .alloc [.const (.int 16)] τ e) Q :=
  pre_conseq (fun _ h => emp_sep h) <|
    letOp_rule rfl (op_frame R (alloc_axiom 16 (by decide)))
      (fun _ => pre_conseq (fun _ h => sep_ex_pure_left h)
        (pre_ex (fun pb => pre_pure (fun hv => by subst hv; exact pre_conseq (fun _ h => sep_comm h) (hk pb)))))

/-! The sum, and the postcondition. -/

/-- The sum of the cells p, p+1, …, p+k−1 (none when k ≤ 0), by recursion (no big-operator import). -/
def sumN (f : Int → Int) (p : Int) : Nat → Int
  | 0 => 0
  | k + 1 => sumN f p k + f (p + k)

def sumTo (f : Int → Int) (p k : Int) : Int := sumN f p k.toNat

theorem sumTo_succ (f : Int → Int) (p i : Int) (hi : 0 ≤ i) : sumTo f p (i + 1) = sumTo f p i + f (p + i) := by
  unfold sumTo
  rw [show (i + 1).toNat = i.toNat + 1 by omega]
  simp only [sumN, Int.toNat_of_nonneg hi]

theorem sumTo_zero (f : Int → Int) (p : Int) : sumTo f p 0 = 0 := rfl

def Post (p : Int) (L : Nat) (f : Int → Int) (m : Int) : Atom₂ → Assn :=
  fun v σ => v = .const (.int (sumTo f p m)) ∧ RegionAt p L f σ

/-! The loop: T's dispatcher entered at tag 3 (for.cond) with i of m done. -/

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem loop (p pb n0 m : Int) (L : Nat) (f : Int → Int) (hmL : m ≤ L) (hm16 : m ≤ 16)
    (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 255) :
    ∀ (k : Nat) (i s : Int) (g : Int → Int), k = (m - i).toNat → 0 ≤ i → (i ≤ m ∨ i = 0) →
      s = sumTo f p i → 0 ≤ s → s ≤ 255 * i →
      Triple (RegionAt p L f ∗ RegionAt pb 16 g) ((Dl.subst 0 (stA 3 n0 m s i p pb)).subst 0 Fat) (Post p L f m) := by
  intro k
  induction k with
  | zero =>
    intro i s g hk hi0 him hs hs0 hs1
    have hge : ¬ i < m := by omega
    simp only [Dl, t_sumcopy_body, raiseT, raiseA, raiseL, Tm.subst, Atom.subst, Atom.substL, ↓reduceIte,
      Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff]
    refine ite_false_rule rfl (by decide) ?_
    refine ite_false_rule rfl (by decide) ?_
    refine ite_false_rule rfl (by decide) ?_
    refine ite_true_rule rfl (by decide) ?_
    refine ite_false_rule rfl (by simp [S₂, Const.toBool, Const.ofL1, stA, hge]) ?_
    refine app_fix_rule (v := stA 6 n0 m s i p pb) rfl ?_
    simp only [Dl, t_sumcopy_body, raiseT, raiseA, raiseL, Tm.subst, Atom.subst, Atom.substL, ↓reduceIte,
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
    simp only [Dl, t_sumcopy_body, raiseT, raiseA, raiseL, Tm.subst, Atom.subst, Atom.substL, ↓reduceIte,
      Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff]
    refine ite_false_rule rfl (by decide) ?_
    refine ite_false_rule rfl (by decide) ?_
    refine ite_false_rule rfl (by decide) ?_
    refine ite_true_rule rfl (by decide) ?_
    refine ite_true_rule rfl (by simp [S₂, Const.toBool, Const.ofL1, stA, hlt]) ?_
    refine app_fix_rule (v := stA 4 n0 m s i p pb) rfl ?_
    simp only [Dl, t_sumcopy_body, raiseT, raiseA, raiseL, Tm.subst, Atom.subst, Atom.substL, ↓reduceIte,
      Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff]
    refine ite_false_rule rfl (by decide) ?_
    refine ite_false_rule rfl (by decide) ?_
    refine ite_false_rule rfl (by decide) ?_
    refine ite_false_rule rfl (by decide) ?_
    refine ite_true_rule rfl (by decide) ?_
    -- for.body: %5 = src[0+i]; buf[0+i] := %5; %8 = buf[0+i]; %add = s + %8 (nsw); s := %add
    refine ldL (j := 0 + i) rfl ⟨by omega, by omega⟩ ?_
    simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff]
    refine stR (j := 0 + i) (w := f (p + (0 + i))) rfl ⟨by omega, by omega⟩ ?_
    simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff]
    refine ldR (j := 0 + i) rfl ⟨by omega, by omega⟩ ?_
    simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff,
      Function.update_self]
    refine letRet_rule (v := .const (.int (s + f (p + (0 + i))))) rfl ?_
    simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff]
    refine ite_true_rule rfl (by simp [S₂, Const.toBool, Const.ofL1] <;> omega) ?_
    refine app_fix_rule (v := stA 5 n0 m (s + f (p + (0 + i))) i p pb) rfl ?_
    simp only [Dl, t_sumcopy_body, raiseT, raiseA, raiseL, Tm.subst, Atom.subst, Atom.substL, ↓reduceIte,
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
    refine app_fix_rule (v := stA 3 n0 m (s + f (p + (0 + i))) (i + 1) p pb) rfl ?_
    have hs' : s + f (p + (0 + i)) = sumTo f p (i + 1) := by rw [sumTo_succ f p i hi0, hs, zero_add]
    exact ih (i + 1) (s + f (p + (0 + i))) (Function.update g (pb + (0 + i)) (f (p + (0 + i)))) (by omega) (by omega)
      (by omega) hs' (by omega) (by omega)

/-! BF5: the whole program, from the entry block. -/

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem green (p n : Int) (L : Nat) (f : Int → Int) (hL : min n 16 ≤ L) (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 255) :
    Triple (RegionAt p L f) (eSum p n) (Post p L f (min n 16)) := by
  rw [eSum_app]
  refine app_fix_rule rfl ?_
  simp only [Dl, t_sumcopy_body, raiseT, raiseA, raiseL, Tm.subst, Atom.subst, Atom.substL, ↓reduceIte,
    Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff]
  refine ite_true_rule rfl (by decide) ?_
  -- entry: buf := alloc 16; if 16 < n then if.then else if.end
  refine allocL (fun pb => ?_)
  simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff]
  by_cases hn : 16 < n
  · refine ite_true_rule rfl (by simp [S₂, Const.toBool, Const.ofL1, hn]) ?_
    refine app_fix_rule (v := stA 1 n n 0 0 p pb) rfl ?_
    simp only [Dl, t_sumcopy_body, raiseT, raiseA, raiseL, Tm.subst, Atom.subst, Atom.substL, ↓reduceIte,
      Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff]
    refine ite_false_rule rfl (by decide) ?_
    refine ite_true_rule rfl (by decide) ?_
    refine app_fix_rule (v := stA 2 n 16 0 0 p pb) rfl ?_
    simp only [Dl, t_sumcopy_body, raiseT, raiseA, raiseL, Tm.subst, Atom.subst, Atom.substL, ↓reduceIte,
      Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff]
    refine ite_false_rule rfl (by decide) ?_
    refine ite_false_rule rfl (by decide) ?_
    refine ite_true_rule rfl (by decide) ?_
    refine app_fix_rule (v := stA 3 n 16 0 0 p pb) rfl ?_
    have hm : min n 16 = 16 := by omega
    rw [hm]
    exact loop p pb n 16 L f (by omega) le_rfl hf _ 0 0 _ rfl le_rfl (Or.inr rfl) (sumTo_zero f p).symm le_rfl (by omega)
  · refine ite_false_rule rfl (by simp [S₂, Const.toBool, Const.ofL1, hn]) ?_
    refine app_fix_rule (v := stA 2 n n 0 0 p pb) rfl ?_
    simp only [Dl, t_sumcopy_body, raiseT, raiseA, raiseL, Tm.subst, Atom.subst, Atom.substL, ↓reduceIte,
      Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff]
    refine ite_false_rule rfl (by decide) ?_
    refine ite_false_rule rfl (by decide) ?_
    refine ite_true_rule rfl (by decide) ?_
    refine app_fix_rule (v := stA 3 n n 0 0 p pb) rfl ?_
    have hm : min n 16 = n := by omega
    rw [hm]
    exact loop p pb n n L f (by omega) (by omega) hf _ 0 0 _ rfl le_rfl (Or.inr rfl) (sumTo_zero f p).symm le_rfl (by omega)

/-- BF5, carried to S1 by `s1_refines` (partial correctness, as `Triple` is): from any store whose `src` part meets the contract,
  with any disjoint frame, every FINISHING L2 run of the lifted program is matched by an S1 run of T's own term to `done` with
  the clamped sum, ending in the same store. Termination is not part of `Triple`, so it is not claimed here. -/
theorem green_s1 (p n : Int) (L : Nat) (f : Int → Int) (hL : min n 16 ≤ L) (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 255)
    (σ σf : Store) (hσ : RegionAt p L f σ) (hd : Store.Disj σ σf) (hwf : Store.WF (σ ⊎ σf))
    (a : Atom₂) (σ' : Store) (hrun : Steps₂ (eSum p n, σ ⊎ σf) (.ret a, σ')) :
    ∃ k, IRN k (.run (t_sumcopy p n) [] [], σ ⊎ σf) (.done (.const (.int (sumTo f p (min n 16)))), σ') := by
  obtain ⟨-, hpost⟩ := green p n L f hL hf σ σf hσ hd hwf
  obtain ⟨v, σq, hv, -, -, -, hq⟩ := hpost a σ' hrun
  obtain ⟨-, hret, -, -⟩ := s1_refines (eSum p n) (frag_sum p n) (σ ⊎ σf)
  obtain ⟨k, hk⟩ := hret a σ' v hrun hv
  rw [hq.1] at hk
  exact ⟨k, by simpa [lift_sum, valOf] using hk⟩

end Brownfield

#print axioms Brownfield.loop
#print axioms Brownfield.green
#print axioms Brownfield.green_s1
