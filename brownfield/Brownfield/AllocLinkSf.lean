/-
  STATUS-vir row 599, arm (V) of DESIGN-ALLOC-LINK (PREDICTIONS-ALLOC-LINK AL1, AL2): sum_copy's DEFAULT term (T's alloc/free
  translation, greenL) and its FRAME term (`--frame-cap`, the one the x86 chain proves, greenF) from ONE store. L2's frame rule
  puts greenL on greenF's precondition, so under BF5's contract neither faults and both return `b32 (sumTo f p (min n 16))`.
  It closes the value half of T's alloc→frame step at the contract the x86 claim already assumes; no step correspondence.
-/
import Brownfield.TLGreen2
import Brownfield.GreenSumCopyFcv

namespace Brownfield.SFL
open VIRC VIRL1 VIRL2 Brownfield

/-- AL1: the two triples at the ONE precondition `RegionAt p L f ∗ RegionAt pb 16 g`. -/
theorem alloc_frame_triples (p pb n : Int) (L : Nat) (f g : Int → Int) (hn1 : -2147483648 ≤ n) (hn2 : n < 2147483648)
    (hL : min n 16 ≤ L) (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 255) :
    Triple (RegionAt p L f ∗ RegionAt pb 16 g) (raiseT (tl_sum_copy p n))
        (fun v => PostL p L f (min n 16) v ∗ RegionAt pb 16 g) ∧
      Triple (RegionAt p L f ∗ RegionAt pb 16 g) (SF.eSf' pb p n) (SF.PostF p pb L f (min n 16)) :=
  ⟨VIRL2.frame (RegionAt pb 16 g) (greenL p n L f hn1 hn2 hL hf), SF.greenF p pb n L f g hn1 hn2 hL hf⟩

/-- AL2: from one store, any returned value of either term is `b32 (sumTo f p (min n 16))`. -/
theorem alloc_frame_value (p pb n : Int) (L : Nat) (f g : Int → Int) (hn1 : -2147483648 ≤ n) (hn2 : n < 2147483648)
    (hL : min n 16 ≤ L) (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 255)
    (σ σf : Store) (hP : (RegionAt p L f ∗ RegionAt pb 16 g) σ) (hd : Store.Disj σ σf) (hwf : Store.WF (σ ⊎ σf))
    (a₁ a₂ : Atom₂) (σ₁ σ₂ : Store)
    (h₁ : Steps₂ (raiseT (tl_sum_copy p n), σ ⊎ σf) (.ret a₁, σ₁)) (h₂ : Steps₂ (SF.eSf' pb p n, σ ⊎ σf) (.ret a₂, σ₂)) :
    a₁.eval = some (b32 (sumTo f p (min n 16))) ∧ a₂.eval = some (b32 (sumTo f p (min n 16))) := by
  obtain ⟨T₁, T₂⟩ := alloc_frame_triples p pb n L f g hn1 hn2 hL hf
  obtain ⟨v₁, σq₁, he₁, -, -, -, hq₁⟩ := (T₁ σ σf hP hd hwf).2 a₁ σ₁ h₁
  obtain ⟨v₂, σq₂, he₂, -, -, -, hq₂⟩ := (T₂ σ σf hP hd hwf).2 a₂ σ₂ h₂
  obtain ⟨s₁, s₂, -, -, ⟨hv₁, -⟩, -⟩ := hq₁
  obtain ⟨hv₂, -⟩ := hq₂
  exact ⟨he₁.trans (congrArg some hv₁), he₂.trans (congrArg some hv₂)⟩

end Brownfield.SFL

#print axioms Brownfield.SFL.alloc_frame_triples
#print axioms Brownfield.SFL.alloc_frame_value
