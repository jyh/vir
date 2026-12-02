/-
  STATUS-vir row 573 stage 3 (PREDICTIONS-S2B-SRC-B): `SrcInRange` is carried between two CLOSED terms with one `lowerT`.
  `inRangeRun_of_src` (NoOvfSrc, through the B copy) takes the source fact to the IR run; this file takes it back to ANY source
  term the same IR state Matches. S1's `sim_step` matches every ⟶₂ step by IR steps, `normalize` brings a matched letE code to a
  NotLet one under the same plug, and the converse of `match_stepInR` reads the head off the IR operands. GENERIC: no program is
  named. The compiler and the B files are imported and not edited.
-/
import Brownfield.S2B.NoOvfSrcB

namespace Brownfield.ST
open VIRC VIRL1 VIRL2

/-! ## Values evaluate no prim -/

/-- The shape of an evaluation result: constants, closures, and pairs and injections of those. -/
def IsV : Atom₂ → Prop
  | .const _ => True
  | .lam _ _ => True
  | .fix _ _ _ => True
  | .pair a b => IsV a ∧ IsV b
  | .inl _ a => IsV a
  | .inr _ a => IsV a
  | _ => False

theorem eval_isV : ∀ (a : Atom₂) {v : Atom₂}, Atom.eval a = some v → IsV v
  | .var _, _, h => by simp [Atom.eval] at h
  | .const _, _, h => by simp [Atom.eval] at h; subst h; trivial
  | .prim _ _, _, h => by
      simp only [Atom.eval, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨_, _, _, _, _, _, rfl⟩ := h; trivial
  | .lam _ _, _, h => by simp [Atom.eval] at h; subst h; trivial
  | .fix _ _ _, _, h => by simp [Atom.eval] at h; subst h; trivial
  | .pair a₁ a₂, _, h => by
      simp only [Atom.eval, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨v₁, h₁, v₂, h₂, rfl⟩ := h
      exact ⟨eval_isV a₁ h₁, eval_isV a₂ h₂⟩
  | .fst a, _, h => by
      simp only [Atom.eval, Option.bind_eq_some_iff] at h
      obtain ⟨u, hu, hm⟩ := h
      have := eval_isV a hu
      cases u with
      | pair u₁ u₂ => simp at hm; subst hm; exact this.1
      | _ => simp at hm
  | .snd a, _, h => by
      simp only [Atom.eval, Option.bind_eq_some_iff] at h
      obtain ⟨u, hu, hm⟩ := h
      have := eval_isV a hu
      cases u with
      | pair u₁ u₂ => simp at hm; subst hm; exact this.2
      | _ => simp at hm
  | .inl _ a, _, h => by
      simp only [Atom.eval, Option.map_eq_some_iff] at h
      obtain ⟨u, hu, rfl⟩ := h; exact (show IsV u from eval_isV a hu)
  | .inr _ a, _, h => by
      simp only [Atom.eval, Option.map_eq_some_iff] at h
      obtain ⟨u, hu, rfl⟩ := h; exact (show IsV u from eval_isV a hu)

theorem isV_inR : ∀ {a : Atom₂}, IsV a → Atom.InR₂ a
  | .const _, _ => trivial
  | .lam _ _, _ => trivial
  | .fix _ _ _, _ => trivial
  | .pair a b, h => ⟨isV_inR (a := a) h.1, isV_inR (a := b) h.2⟩
  | .inl _ a, h => isV_inR (a := a) h
  | .inr _ a, h => isV_inR (a := a) h
  | .var _, h => h.elim
  | .prim _ _, h => h.elim
  | .fst _, h => h.elim
  | .snd _, h => h.elim

/-! ## The converse of `ARel.inR` -/

theorem inR₂_of_valOf : ∀ {w : Atom₂}, (valOf w).inR → Atom.inR₂ w := by
  intro w h
  cases w with
  | const c => cases c <;> simp_all [Atom.inR₂, valOf, Val.inR]
  | _ => simp [Atom.inR₂]

mutual
theorem ARel.inR_conv : ∀ {vs o a}, ARel 0 vs o a → Good vs → Opd.InR (vs.map valOf) o → Atom.InR₂ a
  | _, _, _, .varL h, _, _ => absurd h (Nat.not_lt_zero _)
  | _, _, _, .varV (v := w) _ hw, hg, _ => isV_inR (eval_isV w (hg w (List.mem_of_getElem? hw)).2.2)
  | _, _, _, .const, _, _ => trivial
  | _, _, _, .lam _ _, _, _ => trivial
  | _, _, _, .fix _ _, _, _ => trivial
  | _, _, _, .prim (p := p) h, hg, ho => by
      simp only [Opd.InR] at ho
      simp only [Atom.InR₂]
      refine ⟨ARelL.inR_conv h hg ho.1, fun w hw => inR₂_of_valOf (ho.2 _ ?_)⟩
      rw [ARel.eval (.prim h) hg, hw]; rfl
  | _, _, _, .pair h₁ h₂, hg, ho => by
      simp only [Opd.InR] at ho
      simp only [Atom.InR₂]; exact ⟨ARel.inR_conv h₁ hg ho.1, ARel.inR_conv h₂ hg ho.2⟩
  | _, _, _, .fst h, hg, ho => by simp only [Opd.InR] at ho; simp only [Atom.InR₂]; exact ARel.inR_conv h hg ho
  | _, _, _, .snd h, hg, ho => by simp only [Opd.InR] at ho; simp only [Atom.InR₂]; exact ARel.inR_conv h hg ho
  | _, _, _, .inl h, hg, ho => by simp only [Opd.InR] at ho; simp only [Atom.InR₂]; exact ARel.inR_conv h hg ho
  | _, _, _, .inr h, hg, ho => by simp only [Opd.InR] at ho; simp only [Atom.InR₂]; exact ARel.inR_conv h hg ho
theorem ARelL.inR_conv : ∀ {vs os as}, ARelL 0 vs os as → Good vs → Opd.InRL (vs.map valOf) os → Atom.InRL₂ as
  | _, _, _, .nil, _, _ => trivial
  | _, _, _, .cons h hs, hg, ho => by
      simp only [Opd.InRL] at ho
      simp only [Atom.InRL₂]; exact ⟨ARel.inR_conv h hg ho.1, ARelL.inR_conv hs hg ho.2⟩
end

/-- A NotLet code whose IR step is on in-range operands has a source head in range. -/
theorem trel_headInR {vs : List Atom₂} {c : Code} {t : Tm₂} {k : List Frame} {σ : Store} (hr : TRel 0 vs c t)
    (hg : Good vs) (hl : NotLet c) (hs : StepInR (.run c (vs.map valOf) k, σ)) : Tm.HeadInR t := by
  cases hr with
  | ret h => exact ARel.inR_conv h hg hs
  | letE _ _ => exact absurd hl id
  | letOp hos _ => exact ARelL.inR_conv hos hg hs
  | app h₁ h₂ => exact ⟨ARel.inR_conv h₁ hg hs.1, ARel.inR_conv h₂ hg hs.2⟩
  | ite h _ _ => exact ARel.inR_conv h hg hs
  | case h _ _ => exact ARel.inR_conv h hg hs

/-! ## Every reachable source configuration is matched by a reachable IR state -/

theorem src_reach : ∀ {S₀ S : Config}, Steps₂ S₀ S → ∀ {I₀}, Match I₀ S₀ → ∃ n I, IRN n I₀ I ∧ Match I S
  | _, _, .refl _, I₀, hm => ⟨0, I₀, .refl _, hm⟩
  | _, _, .step h₁ h₂, _, hm => by
      obtain ⟨n, I', hn, hm'⟩ := sim_step hm h₁
      obtain ⟨n', I'', hn', hm''⟩ := src_reach h₂ hm'
      exact ⟨_, I'', IRN.trans hn hn', hm''⟩

/-- **src_of_irRun.** An IR run on in-range operands throughout keeps every source configuration it Matches in range. -/
theorem src_of_irRun {I₀ : St × Store} {S₀ : Config} (h0 : Match I₀ S₀) (hI : InRangeRun I₀) : SrcInRange S₀ := by
  intro S hS
  obtain ⟨n, I, hn, hm⟩ := src_reach hS h0
  cases hm with
  | mk hg hr hk =>
    rename_i c vs k fs t σ
    obtain ⟨n₀, c', k', fs', t', hn₀, hr', hk', hp, hl⟩ := normalize c (σ := σ) hg hr hk
    have hs := hI _ _ (IRN.trans hn hn₀)
    have ht := trel_headInR (k := k') (σ := σ) hr' hg hl hs
    show Tm.HeadInR (plug fs t)
    rw [← hp, plug_headInR]
    exact ht

/-- **srcInRange_transfer.** Two closed fragment terms with ONE `lowerT`: in range from one start, in range from the other. -/
theorem srcInRange_transfer {t t' : Tm₂} (σ : Store) (hok : Fragment.ok t = true) (hok' : Fragment.ok t' = true)
    (hlow : lowerT t = lowerT t') (h : SrcInRange (t, σ)) : SrcInRange (t', σ) := by
  simp only [Fragment.ok, Bool.and_eq_true] at hok hok'
  have hg : Good [] := fun w hw => by cases hw
  have m : Match (.run (lowerT t) (([] : List Atom₂).map valOf) [], σ) (plug [] t, σ) :=
    Match.mk hg (lowerT_rel t hok.1 hok.2) .nil
  have m' : Match (.run (lowerT t) (([] : List Atom₂).map valOf) [], σ) (plug [] t', σ) := by
    rw [hlow]; exact Match.mk hg (lowerT_rel t' hok'.1 hok'.2) .nil
  exact src_of_irRun m' (inRangeRun_of_src m h)

end Brownfield.ST

#print axioms Brownfield.ST.eval_isV
#print axioms Brownfield.ST.ARel.inR_conv
#print axioms Brownfield.ST.src_of_irRun
#print axioms Brownfield.ST.srcInRange_transfer
