/-
  STATUS-vir row 826 stage S3a (PREDICTIONS-UNESC-W-X86-S3A; HAND-WRITTEN, generic: names no program). `SrcInRange` through T's
  `--in-tag` DISPATCH, a let-bound `ite` whose arms are LOAD ARMS:
    `letE (ite c₁ L₁ (ite c₂ L₂ L₃)) rest`,  each `Lᵢ = letE (ret kᵢ) (letOp load [var 0, iᵢ] (ret (var 0)))`
  (a read through a tagged pointer: tag 1 reads region s1, tag 2 region s2, any other tag a load at −1, which faults). The W twin
  has 11 (tools/letite_census.py: 20 let-bound `ite`s = 11 dispatches + 9 poison joins, 0 unmatched). SrcSel's `srcR_sel` takes
  `ret` arms only, SrcRJ's `srcR_pj` and SrcGc's `srcR_gc` a `ret 0` then-arm; none matches a dispatch.
  - `opStep_load_int`: a load's result is an integer constant, on the store it started with;
  - `ldArm_ret`: a load arm returns an integer constant, on the store it started with (whatever its index; a faulting load
    never returns, so the claim is vacuous there);
  - `steps₂_ite_ret`: a returning run of an `ite` is a returning run of one of its arms;
  - `disp_head_ret`: the dispatch's head returns an integer constant, on the store it started with;
  - `srcR_disp`: the statement is in range when its two tests and three arms are, and the rest is at EVERY integer (SrcR's
    `srcR_ld` form: the rule claims nothing about the loaded value). The tests are SPLIT, never decided: at stage 3 a tag is a
    loaded cell;
  - `vstepRSNJGD`/`vrunRSNJGD`: SrcGc's `vstepRSNJG` with the dispatch tried FIRST (its pattern, a load arm in the then-arm,
    matches no select, poison join or gep-chain join, whose then-arms are `ret`s).
  SrcR, SrcRS, SrcRJ, SrcRN, StepJ, SrcSel and SrcGc are not edited.
  The rule names no tag: the helm's condition rides with its USE (under --in-tag the caller's pointer array holds TAGS, not
  addresses, so the W twin is not byte-for-byte sudo's caller).
-/
import Brownfield.S2B.SrcGc

namespace Brownfield.SR
open VIRC VIRL1 VIRL2 Brownfield

/-- A load's result is an integer constant, on the store it started with. -/
theorem opStep_load_int {vs : List Atom₂} {σ σ' : Store} {v : Atom₂} (h : opStep .load vs σ = some (v, σ')) :
    (∃ n : Int, v = .const (.int n)) ∧ σ' = σ := by
  unfold opStep at h
  split at h
  all_goals first
    | contradiction
    | (simp at h; done)
    | (simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h; obtain ⟨n, -, rfl, rfl⟩ := h; exact ⟨⟨n, rfl⟩, rfl⟩)

/-- **ldArm_ret.** A load arm returns an integer constant, on the store it started with. -/
theorem ldArm_ret {τ τ' : Ty₂} {k i a : Atom₂} {σ σ' : Store}
    (h : Steps₂ (.letE τ (.ret k) (.letOp .load [.var 0, i] τ' (.ret (.var 0))), σ) (.ret a, σ')) :
    (∃ n : Int, a = .const (.int n)) ∧ σ' = σ := by
  cases h with
  | step h₃ h₄ =>
    rcases step₂_letE_inv h₃ with ⟨e₁', σ'', hs, -⟩ | ⟨a', v, he, hv, hc⟩
    · exact absurd hs no_step_ret
    · cases hc
      simp only [Tm.subst, Atom.substL, Atom.subst, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceEqDiff] at h₄
      cases h₄ with
      | step h₅ h₆ =>
        cases h₅ with
        | pure hp' => cases hp'
        | op hvs hop =>
          obtain ⟨⟨n, rfl⟩, rfl⟩ := opStep_load_int hop
          simp only [Tm.subst, Atom.subst, ↓reduceIte, Nat.reduceLT, Nat.reduceEqDiff] at h₆
          cases h₆ with
          | refl => exact ⟨⟨n, rfl⟩, rfl⟩
          | step h₇ _ => exact absurd h₇ no_step_ret

/-- A returning run of an `ite` is a returning run of one of its arms. -/
theorem steps₂_ite_ret {c a : Atom₂} {e₁ e₂ : Tm₂} {σ σ' : Store}
    (h : Steps₂ (.ite c e₁ e₂, σ) (.ret a, σ')) : Steps₂ (e₁, σ) (.ret a, σ') ∨ Steps₂ (e₂, σ) (.ret a, σ') := by
  cases h with
  | step h₁ h₂ =>
    cases h₁ with
    | pure hp =>
      cases hp with
      | iteT _ _ => exact .inl h₂
      | iteF _ _ => exact .inr h₂

/-- **disp_head_ret.** The dispatch's head returns an integer constant, on the store it started with. -/
theorem disp_head_ret {τ₁ τ₁' τ₂ τ₂' τ₃ τ₃' : Ty₂} {c₁ c₂ k₁ k₂ k₃ i₁ i₂ i₃ a : Atom₂} {σ σ' : Store}
    (h : Steps₂ (.ite c₁ (.letE τ₁ (.ret k₁) (.letOp .load [.var 0, i₁] τ₁' (.ret (.var 0))))
      (.ite c₂ (.letE τ₂ (.ret k₂) (.letOp .load [.var 0, i₂] τ₂' (.ret (.var 0))))
        (.letE τ₃ (.ret k₃) (.letOp .load [.var 0, i₃] τ₃' (.ret (.var 0))))), σ) (.ret a, σ')) :
    (∃ n : Int, a = .const (.int n)) ∧ σ' = σ := by
  rcases steps₂_ite_ret h with h | h
  · exact ldArm_ret h
  · rcases steps₂_ite_ret h with h | h
    · exact ldArm_ret h
    · exact ldArm_ret h

/-- **srcR_disp.** A dispatch is in range when its two tests and its three arms are, and the rest is in range at every integer. -/
theorem srcR_disp {τ τ₁ τ₁' τ₂ τ₂' τ₃ τ₃' : Ty₂} {c₁ c₂ k₁ k₂ k₃ i₁ i₂ i₃ : Atom₂} {rest : Tm₂} {σ : Store}
    (hc₁ : Atom.InR₂ c₁) (hc₂ : Atom.InR₂ c₂)
    (h₁ : SrcInRange (.letE τ₁ (.ret k₁) (.letOp .load [.var 0, i₁] τ₁' (.ret (.var 0))), σ))
    (h₂ : SrcInRange (.letE τ₂ (.ret k₂) (.letOp .load [.var 0, i₂] τ₂' (.ret (.var 0))), σ))
    (h₃ : SrcInRange (.letE τ₃ (.ret k₃) (.letOp .load [.var 0, i₃] τ₃' (.ret (.var 0))), σ))
    (hrest : ∀ n : Int, SrcInRange (rest.subst 0 (.const (.int n)), σ)) :
    SrcInRange (.letE τ (.ite c₁ (.letE τ₁ (.ret k₁) (.letOp .load [.var 0, i₁] τ₁' (.ret (.var 0))))
      (.ite c₂ (.letE τ₂ (.ret k₂) (.letOp .load [.var 0, i₂] τ₂' (.ret (.var 0))))
        (.letE τ₃ (.ret k₃) (.letOp .load [.var 0, i₃] τ₃' (.ret (.var 0)))))) rest, σ) :=
  srcR_letE (Brownfield.SRS.srcR_iteB hc₁ h₁ (Brownfield.SRS.srcR_iteB hc₂ h₂ h₃))
    (fun a v σ' hs hv => by obtain ⟨⟨n, rfl⟩, rfl⟩ := disp_head_ret hs; cases hv; exact hrest n)

end Brownfield.SR

namespace Brownfield
open VIRC VIRL1 VIRL2

/-- SrcGc's `vstepRSNJG` with the dispatch tried FIRST. -/
macro "vstepRSNJGD" : tactic => `(tactic| first
  | refine Brownfield.SR.srcR_disp (by hinr [Atom.InR₂]) (by hinr [Atom.InR₂]) ?_ ?_ ?_ (fun _ => ?_)
  | vstepRSNJG)

syntax "vrunRSNJGD " ident : tactic
macro_rules
  | `(tactic| vrunRSNJGD $h) => `(tactic| ((try vnorm $h); repeat (any_goals (vstepRSNJGD; try vnorm $h))))

end Brownfield

/-! ## Witnesses (S3a-ARM: the same two examples under SrcGc's `vrunRSNJG` are attempts/S3aDispArm.lean, the red first) -/
namespace Brownfield.SR.DispWit
open VIRC VIRL1 VIRL2 Brownfield

-- @@ARM-BEGIN@@
/-- E1: a dispatch on a constant tag (1), its rest returning the loaded cell. -/
example (σ : Store) :
    SrcInRange (.letE tunit (.ite (.prim .eq [.const (.int 1), .const (.int 1)])
        (.letE tunit (.ret (.const (.cap 7))) (.letOp .load [.var 0, .prim .add [.const (.int 0), .const (.int 3)]] tunit (.ret (.var 0))))
        (.ite (.prim .eq [.const (.int 1), .const (.int 2)])
          (.letE tunit (.ret (.const (.cap 8))) (.letOp .load [.var 0, .prim .add [.const (.int 0), .const (.int 3)]] tunit (.ret (.var 0))))
          (.letE tunit (.ret (.const (.cap 7))) (.letOp .load [.var 0, .const (.int (-1))] tunit (.ret (.var 0))))))
      (.ret (.var 0)), σ) := by
  vrunRSNJGD Nat.add_zero

/-- E2: a dispatch on a FREE tag t (a loaded cell at stage 3): the tests are split, every arm walked. -/
example (t : Int) (σ : Store) :
    SrcInRange (.letE tunit (.ite (.prim .eq [.const (.int t), .const (.int 1)])
        (.letE tunit (.ret (.const (.cap 7))) (.letOp .load [.var 0, .prim .add [.const (.int 0), .const (.int 3)]] tunit (.ret (.var 0))))
        (.ite (.prim .eq [.const (.int t), .const (.int 2)])
          (.letE tunit (.ret (.const (.cap 8))) (.letOp .load [.var 0, .prim .add [.const (.int 0), .const (.int 3)]] tunit (.ret (.var 0))))
          (.letE tunit (.ret (.const (.cap 7))) (.letOp .load [.var 0, .const (.int (-1))] tunit (.ret (.var 0))))))
      (.ret (.var 0)), σ) := by
  vrunRSNJGD Nat.add_zero
-- @@ARM-END@@

end Brownfield.SR.DispWit

#print axioms Brownfield.SR.opStep_load_int
#print axioms Brownfield.SR.ldArm_ret
#print axioms Brownfield.SR.steps₂_ite_ret
#print axioms Brownfield.SR.disp_head_ret
#print axioms Brownfield.SR.srcR_disp
