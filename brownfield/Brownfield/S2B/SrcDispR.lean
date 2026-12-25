/-
  STATUS-vir row 827 stage S3b0 (PREDICTIONS-UNESC-W-X86-S3B0; HAND-WRITTEN, generic: names no program). S3a's dispatch rule
  `srcR_disp` with the load's REGION FACTS KEPT, as SrcRS's `srcR_ldR` keeps what SrcR's `srcR_ld` discards. The dispatch is
    `letE (ite c₁ L₁ (ite c₂ L₂ L₃)) rest`,  `Lᵢ = letE (ret kᵢ) (letOp load [var 0, iᵢ] (ret (var 0)))`,
  with L₁ reading region p₁ at index j₁, L₂ region p₂ at j₂, and L₃ a load at a NEGATIVE constant (it never returns).
  - `ldArmR_bound`: a load arm that returns read inside its region (`0 ≤ j < m`);
  - `ldArm_neg`: a load arm at a negative constant index never returns (SrcRJ's `opStep_load_neg`);
  - `dispR_head_bound`: a dispatch head that returns read inside region p₁ or region p₂;
  - `srcR_dispR`: `srcR_disp` with the rest proved only under `(0 ≤ j₁ ∧ j₁ < m₁) ∨ (0 ≤ j₂ ∧ j₂ < m₂)`, at every integer;
  - `vstepRSNJGDR`/`vrunRSNJGDR`: `srcR_dispR` FIRST (its caps assigned by the `rfl` terms before the `by assumption` blocks
    run, so the lookup facts are found by cap), then S3a's `vstepRSNJGD` (which falls back to `srcR_disp`).
  SrcR, SrcRS, SrcRJ, SrcGc and SrcDisp are not edited.
  The rule names no tag: the helm's condition rides with its USE (under --in-tag the caller's pointer array holds TAGS, not
  addresses, so the W twin is not byte-for-byte sudo's caller).
-/
import Brownfield.S2B.SrcDisp

namespace Brownfield.SR
open VIRC VIRL1 VIRL2 Brownfield

/-- **ldArmR_bound.** A load arm that returns read inside its region. -/
theorem ldArmR_bound {τ τ' : Ty₂} {k i a : Atom₂} {σ σ' : Store} {p j : Int} {m : Nat}
    (hR : σ.R.lookup p = some m) (hk : Atom.eval k = some (.const (.cap p)))
    (hi : Atom.eval (Atom.subst i 0 (.const (.cap p))) = some (.const (.int j)))
    (h : Steps₂ (.letE τ (.ret k) (.letOp .load [.var 0, i] τ' (.ret (.var 0))), σ) (.ret a, σ')) :
    0 ≤ j ∧ j < (m : Int) := by
  cases h with
  | step h₃ h₄ =>
    rcases step₂_letE_inv h₃ with ⟨e₁', σ'', hs, -⟩ | ⟨a', v, he, hv, hc⟩
    · exact absurd hs no_step_ret
    · cases he
      rw [hk] at hv
      cases hv
      cases hc
      simp only [Tm.subst, Atom.substL, Atom.subst, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT] at h₄
      cases h₄ with
      | step h₅ _ =>
        cases h₅ with
        | pure hp' => cases hp'
        | op hvs hop =>
          have hvs' : Atom.evalL ([.const (.cap p), Atom.subst i 0 (.const (.cap p))] : List Atom₂) =
              some [.const (.cap p), .const (.int j)] := by
            simp [Atom.evalL, Atom.eval, hi]
          rw [hvs'] at hvs
          cases hvs
          simp only [opStep, Option.map_eq_some_iff, Prod.mk.injEq] at hop
          obtain ⟨n, hn, -, -⟩ := hop
          exact Brownfield.SRS.load_bound hn hR

/-- **ldArm_neg.** A load arm at a negative constant index never returns. -/
theorem ldArm_neg {τ τ' : Ty₂} {k a : Atom₂} {σ σ' : Store} {j : Int} (hj : j < 0)
    (h : Steps₂ (.letE τ (.ret k) (.letOp .load [.var 0, .const (.int j)] τ' (.ret (.var 0))), σ) (.ret a, σ')) : False := by
  cases h with
  | step h₃ h₄ =>
    rcases step₂_letE_inv h₃ with ⟨e₁', σ'', hs, -⟩ | ⟨a', v, he, hv, hc⟩
    · exact absurd hs no_step_ret
    · cases hc
      simp only [Tm.subst, Atom.substL, Atom.subst, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT] at h₄
      cases h₄ with
      | step h₅ _ =>
        cases h₅ with
        | pure hp' => cases hp'
        | op hvs hop =>
          obtain ⟨x, rfl⟩ := evalL_two_const hvs
          exact opStep_load_neg hj hop

/-- **dispR_head_bound.** A dispatch head that returns read inside the region of the arm it took: p₁'s or p₂'s. -/
theorem dispR_head_bound {τ₁ τ₁' τ₂ τ₂' τ₃ τ₃' : Ty₂} {c₁ c₂ k₁ k₂ k₃ i₁ i₂ a : Atom₂} {σ σ' : Store}
    {p₁ p₂ j₁ j₂ j₃ : Int} {m₁ m₂ : Nat}
    (hR₁ : σ.R.lookup p₁ = some m₁) (hR₂ : σ.R.lookup p₂ = some m₂)
    (hk₁ : Atom.eval k₁ = some (.const (.cap p₁))) (hk₂ : Atom.eval k₂ = some (.const (.cap p₂)))
    (hi₁ : Atom.eval (Atom.subst i₁ 0 (.const (.cap p₁))) = some (.const (.int j₁)))
    (hi₂ : Atom.eval (Atom.subst i₂ 0 (.const (.cap p₂))) = some (.const (.int j₂))) (hj₃ : j₃ < 0)
    (h : Steps₂ (.ite c₁ (.letE τ₁ (.ret k₁) (.letOp .load [.var 0, i₁] τ₁' (.ret (.var 0))))
      (.ite c₂ (.letE τ₂ (.ret k₂) (.letOp .load [.var 0, i₂] τ₂' (.ret (.var 0))))
        (.letE τ₃ (.ret k₃) (.letOp .load [.var 0, .const (.int j₃)] τ₃' (.ret (.var 0))))), σ) (.ret a, σ')) :
    (0 ≤ j₁ ∧ j₁ < (m₁ : Int)) ∨ (0 ≤ j₂ ∧ j₂ < (m₂ : Int)) := by
  rcases steps₂_ite_ret h with h | h
  · exact .inl (ldArmR_bound hR₁ hk₁ hi₁ h)
  · rcases steps₂_ite_ret h with h | h
    · exact .inr (ldArmR_bound hR₂ hk₂ hi₂ h)
    · exact (ldArm_neg hj₃ h).elim

/-- **srcR_dispR.** A dispatch is in range when its two tests and its three arms are, and the rest is in range at every integer
    UNDER the read's region bound: the first arm's or the second's (the third never returns). -/
theorem srcR_dispR {τ τ₁ τ₁' τ₂ τ₂' τ₃ τ₃' : Ty₂} {c₁ c₂ k₁ k₂ k₃ i₁ i₂ : Atom₂} {rest : Tm₂} {σ : Store}
    {R : Finmap (fun _ : Int => Nat)} {p₁ p₂ j₁ j₂ j₃ : Int} {m₁ m₂ : Nat}
    (hσ : σ.R = R)
    (hk₁ : Atom.eval k₁ = some (.const (.cap p₁))) (hk₂ : Atom.eval k₂ = some (.const (.cap p₂)))
    (hi₁ : Atom.eval (Atom.subst i₁ 0 (.const (.cap p₁))) = some (.const (.int j₁)))
    (hi₂ : Atom.eval (Atom.subst i₂ 0 (.const (.cap p₂))) = some (.const (.int j₂)))
    (hR₁ : R.lookup p₁ = some m₁) (hR₂ : R.lookup p₂ = some m₂) (hj₃ : j₃ < 0)
    (hc₁ : Atom.InR₂ c₁) (hc₂ : Atom.InR₂ c₂)
    (h₁ : SrcInRange (.letE τ₁ (.ret k₁) (.letOp .load [.var 0, i₁] τ₁' (.ret (.var 0))), σ))
    (h₂ : SrcInRange (.letE τ₂ (.ret k₂) (.letOp .load [.var 0, i₂] τ₂' (.ret (.var 0))), σ))
    (h₃ : SrcInRange (.letE τ₃ (.ret k₃) (.letOp .load [.var 0, .const (.int j₃)] τ₃' (.ret (.var 0))), σ))
    (hrest : (0 ≤ j₁ ∧ j₁ < (m₁ : Int)) ∨ (0 ≤ j₂ ∧ j₂ < (m₂ : Int)) →
      ∀ n : Int, SrcInRange (rest.subst 0 (.const (.int n)), σ)) :
    SrcInRange (.letE τ (.ite c₁ (.letE τ₁ (.ret k₁) (.letOp .load [.var 0, i₁] τ₁' (.ret (.var 0))))
      (.ite c₂ (.letE τ₂ (.ret k₂) (.letOp .load [.var 0, i₂] τ₂' (.ret (.var 0))))
        (.letE τ₃ (.ret k₃) (.letOp .load [.var 0, .const (.int j₃)] τ₃' (.ret (.var 0)))))) rest, σ) :=
  srcR_letE (Brownfield.SRS.srcR_iteB hc₁ h₁ (Brownfield.SRS.srcR_iteB hc₂ h₂ h₃))
    (fun a v σ' hs hv => by
      have hb := dispR_head_bound (by rw [hσ]; exact hR₁) (by rw [hσ]; exact hR₂) hk₁ hk₂ hi₁ hi₂ hj₃ hs
      obtain ⟨⟨n, rfl⟩, rfl⟩ := disp_head_ret hs
      cases hv
      exact hrest hb n)

end Brownfield.SR

namespace Brownfield
open VIRC VIRL1 VIRL2

/-- S3a's `vstepRSNJGD` with the region-aware dispatch tried FIRST. The `rfl` terms assign the caps p₁, p₂ and the indices
    j₁, j₂ (and the conclusion j₃) before the `by` blocks run, so `by assumption` meets each lookup fact BY CAP. A dispatch
    whose regions have no fact in context falls through to `srcR_disp` (the rest at every integer, no bound). -/
macro "vstepRSNJGDR" : tactic => `(tactic| first
  | refine Brownfield.SR.srcR_dispR (by assumption) rfl rfl rfl rfl (by assumption) (by assumption) (by decide)
      (by hinr [Atom.InR₂]) (by hinr [Atom.InR₂]) ?_ ?_ ?_ (fun _ _ => ?_)
  | vstepRSNJGD)

syntax "vrunRSNJGDR " ident : tactic
macro_rules
  | `(tactic| vrunRSNJGDR $h) => `(tactic| ((try vnorm $h); repeat (any_goals (vstepRSNJGDR; try vnorm $h))))

end Brownfield

/-! ## Witnesses (S3b0-ARM: the same two examples under S3a's `vrunRSNJGD` are attempts/S3b0DispRArm.lean, the red first) -/
namespace Brownfield.SR.DispRWit
open VIRC VIRL1 VIRL2 Brownfield

-- @@ARM-BEGIN@@
/-- D1: a dispatch on a FREE tag t reading index `0 + o` (W's strlen read) of region p₁ or p₂, both lengths ≤ 2^60, the context
    allowing o up to 2^62; the rest LOADS p₁ at `o + 3·2^61`, an argument in range only under the read's bound (a load's
    arguments are a head the stepper proves; a `ret` of a prim it never closes, StepJ). Lookup facts p₁ then p₂. -/
example (t o p₁ p₂ : Int) (m₁ m₂ : Nat) (σ : Store) (R : Finmap (fun _ : Int => Nat)) (hσ : σ.R = R)
    (hL₁ : R.lookup p₁ = some m₁) (hL₂ : R.lookup p₂ = some m₂) (hm₁ : m₁ ≤ 2 ^ 60) (hm₂ : m₂ ≤ 2 ^ 60)
    (ho₀ : 0 ≤ o) (ho : o < 2 ^ 62) :
    SrcInRange (.letE tunit (.ite (.prim .eq [.const (.int t), .const (.int 1)])
        (.letE tunit (.ret (.const (.cap p₁))) (.letOp .load [.var 0, .prim .add [.const (.int 0), .const (.int o)]] tunit (.ret (.var 0))))
        (.ite (.prim .eq [.const (.int t), .const (.int 2)])
          (.letE tunit (.ret (.const (.cap p₂))) (.letOp .load [.var 0, .prim .add [.const (.int 0), .const (.int o)]] tunit (.ret (.var 0))))
          (.letE tunit (.ret (.const (.cap p₁))) (.letOp .load [.var 0, .const (.int (-1))] tunit (.ret (.var 0))))))
      (.letOp .load [.const (.cap p₁), .prim .add [.const (.int o), .const (.int 6917529027641081856)]] tunit (.ret (.var 0))), σ) := by
  vrunRSNJGDR Nat.add_zero

/-- D2: D1 at W's `from` read (`(o + 1) − 1`, b19's index), the lookup facts in the OTHER order (p₂ then p₁). -/
example (t o p₁ p₂ : Int) (m₁ m₂ : Nat) (σ : Store) (R : Finmap (fun _ : Int => Nat)) (hσ : σ.R = R)
    (hL₂ : R.lookup p₂ = some m₂) (hL₁ : R.lookup p₁ = some m₁) (hm₁ : m₁ ≤ 2 ^ 60) (hm₂ : m₂ ≤ 2 ^ 60)
    (ho₀ : 0 ≤ o) (ho : o < 2 ^ 62) :
    SrcInRange (.letE tunit (.ite (.prim .eq [.const (.int t), .const (.int 1)])
        (.letE tunit (.ret (.const (.cap p₁))) (.letOp .load [.var 0, .prim .sub [.prim .add [.const (.int o), .const (.int 1)], .const (.int 1)]] tunit (.ret (.var 0))))
        (.ite (.prim .eq [.const (.int t), .const (.int 2)])
          (.letE tunit (.ret (.const (.cap p₂))) (.letOp .load [.var 0, .prim .sub [.prim .add [.const (.int o), .const (.int 1)], .const (.int 1)]] tunit (.ret (.var 0))))
          (.letE tunit (.ret (.const (.cap p₁))) (.letOp .load [.var 0, .const (.int (-1))] tunit (.ret (.var 0))))))
      (.letOp .load [.const (.cap p₁), .prim .add [.const (.int o), .const (.int 6917529027641081856)]] tunit (.ret (.var 0))), σ) := by
  vrunRSNJGDR Nat.add_zero
-- @@ARM-END@@

end Brownfield.SR.DispRWit

#print axioms Brownfield.SR.ldArmR_bound
#print axioms Brownfield.SR.ldArm_neg
#print axioms Brownfield.SR.dispR_head_bound
#print axioms Brownfield.SR.srcR_dispR
