/-
  STATUS-vir row 532 (PREDICTIONS-STEPPER): a BLOCK STEPPER for T's dispatcher. GENERIC: no program is named in this file.
  T (tools/llvm2s1.py:746-749) emits a function's blocks as ONE chain of tag tests, `ite (eq (fst x) k) body_k REST`, in program
  order, with REST ending in T's fault or, under `--no-default`, in the last block's body. `chain` is that shape and `splitN`
  reads a chain back, so a program states `D = chain 0 (splitN N D).1 (splitN N D).2` once, by `rfl`.
  `dispatch` is proved ONCE, by induction on the block list: from a value whose tag is k + j, the chain runs block j. So a block
  entry costs one `enter` line, not a walk of every test before it (Green.lean's method; PRICE-ADLER-TRIPLE Add. 1).
  `jump_congr` lets a loop invariant be stated AT a jump. The tactics: `vnorm h` normalises a block (h is the program's
  closedness lemma for its fix atom, GreenP's `FatP_subst` shape); `vstep` takes one in-block step and FAILS at a jump, an alloc,
  a ret, a branch `omega` cannot decide, or an access whose bound `omega` cannot prove; `vrun h` repeats it.
-/
import Brownfield.Green
import Brownfield.TLGreen

namespace Brownfield
open VIRC VIRL1 VIRL2

/-- T's dispatcher shape: the blocks `bs` tested by tag from k, in order, then the default d. -/
def chain : Nat → List Code → Code → Code
  | _, [], d => d
  | k, b :: bs, d => .ite (.prim .eq [.fst (.var 0), .const (.int k)]) b (chain (k + 1) bs d)

/-- A chain read back into its blocks and its default, by fuel. The tags are checked by the `rfl` that uses it. -/
def splitN : Nat → Code → List Code × Code
  | n + 1, .ite (.prim .eq [.fst (.var 0), .const (.int _)]) b rest => (b :: (splitN n rest).1, (splitN n rest).2)
  | _, c => ([], c)

/-- A Triple is inherited ALONG a pure step (the converse direction of `pure_step_rule`). -/
theorem step_back {P : Assn} {e e' : Tm₂} {Q : Atom₂ → Assn} (hstep : Step e e') (h : Triple P e Q) : Triple P e' Q := by
  intro σ σf hP hd hwf
  obtain ⟨hs, hp⟩ := h σ σf hP hd hwf
  exact ⟨fun c hc => hs c (.step (.pure hstep) hc), fun a σ' hc => hp a σ' (.step (.pure hstep) hc)⟩

/-- Two arguments with the same value make the same jump, so a loop invariant stated AT a jump closes every jump to it. -/
theorem jump_congr {P : Assn} {Q : Atom₂ → Assn} {e : Tm₂} {a a' v : Atom₂}
    (h : Triple P (.app (.fix tunit tunit e) a') Q) (ha : Atom.eval a = some v) (ha' : Atom.eval a' = some v) :
    Triple P (.app (.fix tunit tunit e) a) Q :=
  pure_step_rule (.appFix rfl ha) (det_app (.appFix rfl ha)) (step_back (.appFix rfl ha') h)

/-- `chain`'s tag test, after the dispatcher's two substitutions, from a value whose tag is t. -/
theorem tag_eval {F v : Atom₂} {t : Nat} (hv : Atom.eval (.fst (Atom.subst v 0 F)) = some (.const (.int t))) (k : Nat) :
    Atom.eval (.prim .eq [.fst (Atom.subst v 0 F), .const (.int k)] : Atom₂) =
      some (.const (.bool (decide ((t : Int) = k)))) := by
  have hL : Atom.evalL [Atom.fst (Atom.subst v 0 F), (.const (.int k) : Atom₂)] =
      some [.const (.int t), .const (.int k)] := by
    simp only [Atom.evalL, hv]; rfl
  simp only [Atom.eval, hL]; rfl

/-- DISPATCH, proved once: from a value whose tag is k + j, the chain from k runs block j. -/
theorem dispatch {P : Assn} {Q : Atom₂ → Assn} {F v : Atom₂} {t : Nat}
    (hv : Atom.eval (.fst (Atom.subst v 0 F)) = some (.const (.int t))) :
    ∀ (bs : List Code) (k j : Nat) (d b : Code), bs[j]? = some b → t = k + j →
      Triple P (((raiseT b).subst 0 v).subst 0 F) Q →
      Triple P (((raiseT (chain k bs d)).subst 0 v).subst 0 F) Q := by
  intro bs
  induction bs with
  | nil => intro k j d b hb; simp at hb
  | cons b₀ bs ih =>
    intro k j d b hb ht h
    show Triple P (.ite (.prim .eq [.fst (Atom.subst v 0 F), .const (.int k)])
      (((raiseT b₀).subst 0 v).subst 0 F) (((raiseT (chain (k + 1) bs d)).subst 0 v).subst 0 F)) Q
    cases j with
    | zero =>
      simp at hb
      subst hb
      exact ite_true_rule (tag_eval hv k) (by simp [S₂, Const.toBool]; omega) h
    | succ j =>
      simp at hb
      exact ite_false_rule (tag_eval hv k) (by simp [S₂, Const.toBool]; omega) (ih (k + 1) j d b hb (by omega) h)

/-- The same for the default: a tag past every test runs d (the `--no-default` shape). -/
theorem dispatch_default {P : Assn} {Q : Atom₂ → Assn} {F v : Atom₂} {t : Nat}
    (hv : Atom.eval (.fst (Atom.subst v 0 F)) = some (.const (.int t))) :
    ∀ (bs : List Code) (k : Nat) (d : Code), t = k + bs.length →
      Triple P (((raiseT d).subst 0 v).subst 0 F) Q →
      Triple P (((raiseT (chain k bs d)).subst 0 v).subst 0 F) Q := by
  intro bs
  induction bs with
  | nil => intro k d _ h; exact h
  | cons b₀ bs ih =>
    intro k d ht h
    simp only [List.length_cons] at ht
    show Triple P (.ite (.prim .eq [.fst (Atom.subst v 0 F), .const (.int k)])
      (((raiseT b₀).subst 0 v).subst 0 F) (((raiseT (chain (k + 1) bs d)).subst 0 v).subst 0 F)) Q
    exact ite_false_rule (tag_eval hv k) (by simp [S₂, Const.toBool]; omega) (ih (k + 1) d (by omega) h)

/-- ENTER block t: one application of the dispatcher's fix atom, then `dispatch`. -/
theorem enter {P : Assn} {Q : Atom₂ → Assn} {D d : Code} {bs : List Code} {a v : Atom₂} {b : Code} (t : Nat)
    (hD : D = chain 0 bs d) (ha : Atom.eval a = some v)
    (hv : Atom.eval (.fst (Atom.subst v 0 (.fix tunit tunit (raiseT D)))) = some (.const (.int t)))
    (hb : bs[t]? = some b)
    (h : Triple P (((raiseT b).subst 0 v).subst 0 (.fix tunit tunit (raiseT D))) Q) :
    Triple P (.app (.fix tunit tunit (raiseT D)) a) Q := by
  have h' := dispatch hv bs 0 t d b hb (by omega) h
  rw [← hD] at h'
  exact pure_step_rule (.appFix rfl ha) (det_app (.appFix rfl ha)) h'

/-- ENTER the default: the tag is the block list's length. -/
theorem enter_default {P : Assn} {Q : Atom₂ → Assn} {D d : Code} {bs : List Code} {a v : Atom₂} (t : Nat)
    (hD : D = chain 0 bs d) (ha : Atom.eval a = some v)
    (hv : Atom.eval (.fst (Atom.subst v 0 (.fix tunit tunit (raiseT D)))) = some (.const (.int t)))
    (ht : t = bs.length)
    (h : Triple P (((raiseT d).subst 0 v).subst 0 (.fix tunit tunit (raiseT D))) Q) :
    Triple P (.app (.fix tunit tunit (raiseT D)) a) Q := by
  have h' := dispatch_default hv bs 0 d (by omega) h
  rw [← hD] at h'
  exact pure_step_rule (.appFix rfl ha) (det_app (.appFix rfl ha)) h'

/-- A load from the ONE region of a one-region precondition (Green's `ldR` with an empty left part). Row 530. -/
theorem ld1 {p : Int} {n : Nat} {f : Int → Int} {as : List Atom₂} {τ : Ty₂} {e : Tm₂} {Q : Atom₂ → Assn} {j : Int}
    (hvs : Atom.evalL as = some [.const (.cap p), .const (.int j)]) (hj : 0 ≤ j ∧ j < n)
    (hk : Triple (RegionAt p n f) (e.subst 0 (.const (.int (f (p + j))))) Q) :
    Triple (RegionAt p n f) (.letOp .load as τ e) Q :=
  pre_conseq (fun _ h => emp_sep h) (ldR hvs hj (pre_conseq (fun _ h => sep_emp_inv h) hk))

/-- A branch on a VALUE (row 530: adler's and sum2's): when both arms are safe, the branch is, whichever way it goes. -/
theorem ite_both {P : Assn} {a : Atom₂} {e₁ e₂ : Tm₂} {Q : Atom₂ → Assn} {c : Const} {β : Bool}
    (ha : Atom.eval a = some (.const c)) (hb : S₂.toBool c = some β) (h₁ : Triple P e₁ Q) (h₂ : Triple P e₂ Q) :
    Triple P (.ite a e₁ e₂) Q := by
  cases β with
  | true => exact ite_true_rule ha hb h₁
  | false => exact ite_false_rule ha hb h₂

/-- The layer's decrement and subtraction read by `toNat`, where they do not wrap (row 530: omega meets `(x + c).toNat` as an
  atom, so a loop states its step's `toNat` with these before an IH). -/
theorem toNat_dec64 (x : BitVec 64) (h : 1 ≤ x.toNat) : (x + 18446744073709551615#64).toNat = x.toNat - 1 := by
  have hx := x.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at hx ⊢
  omega

theorem toNat_dec32 (x : BitVec 32) (h : 1 ≤ x.toNat) : (x + 4294967295#32).toNat = x.toNat - 1 := by
  have hx := x.isLt
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at hx ⊢
  omega

theorem toNat_sub64 (x : BitVec 64) (c : Nat) (hc : c < 18446744073709551616) (h : c ≤ x.toNat) :
    (x - BitVec.ofNat 64 c).toNat = x.toNat - c := by
  have hx := x.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.reducePow] at hx ⊢
  omega

/-- Linear arithmetic over Ints, Nats and `BitVec`s read by `toNat`, after the layer's operator names are unfolded. -/
macro "vomega" : tactic => `(tactic| ((try simp only [Bin.ap, Cmp.ap, Width.n] at *); first | omega | bv_omega))

/-- Normalise a block's term: lift, substitute, clean constants. `h` is the program's closedness lemma for its fix atom. -/
syntax "vnorm " ident : tactic
macro_rules
  | `(tactic| vnorm $h) => `(tactic| simp only [raiseT, raiseA, raiseL, Tm.subst, Atom.subst, Atom.substL, Const.ofL1,
      Function.update_self, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff, $h:ident])

/-- One in-block step. It FAILS, and so ends `vrun`, at a jump, an alloc, a ret, and a load, store or free whose bound `omega`
  cannot prove. The region rules are Green.lean's. A branch `vomega` decides from the context takes its one arm; a branch it
  cannot decide (row 530: a VALUE branch) SPLITS into both arms (`ite_both`), and each arm must then be safe.
  Every side condition is a TACTIC after `refine`, never a nested `by`: a nested `by` that fails is logged and replaced by
  `sorry`, so `refine` succeeds and `first` commits to that branch (bf-088, RESULTS-STEPPER). The last alternative is `fail`.
  A branch's condition reaches `omega` in `simp`'s normal form (`0 + i` becomes `i`), so a fact about an opaque atom such as
  `f (p + (0 + i))` must also be in context as `f (p + i)` (bf-090; Green.lean:163 carries the same `hfi'`). -/
macro "vstep" : tactic => `(tactic| first
  | refine letRet_rule rfl ?_
  | refine mopR rfl rfl ?_
  | (refine ite_true_rule rfl ?_ ?_; (simp [S₂, Const.toBool, Const.ofL1, Cmp.ap, Width.n, BitVec.ult, BitVec.ule] <;> vomega))
  | (refine ite_false_rule rfl ?_ ?_; (simp [S₂, Const.toBool, Const.ofL1, Cmp.ap, Width.n, BitVec.ult, BitVec.ule] <;> vomega))
  | (refine ld1 rfl ⟨?_, ?_⟩ ?_; omega; omega)
  | (refine ldL rfl ⟨?_, ?_⟩ ?_; omega; omega)
  | (refine ldR rfl ⟨?_, ?_⟩ ?_; omega; omega)
  | (refine stR rfl ⟨?_, ?_⟩ ?_; omega; omega)
  | refine freeR rfl ?_
  | refine ite_both rfl rfl ?_ ?_
  | fail "vstep: no in-block rule applies")

/-- A block's straight line: normalise, then step until a step fails. -/
syntax "vrun " ident : tactic
macro_rules
  | `(tactic| vrun $h) => `(tactic| ((try vnorm $h); repeat (any_goals (vstep; try vnorm $h))))

end Brownfield

#print axioms Brownfield.dispatch
#print axioms Brownfield.dispatch_default
#print axioms Brownfield.enter
#print axioms Brownfield.enter_default
#print axioms Brownfield.jump_congr
