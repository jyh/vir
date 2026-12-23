/-
  STATUS-vir row 849 stage S12 (PREDICTIONS-DN-S12; HAND-WRITTEN, generic: names no program). THE CONSTANT-IRRELEVANCE FAMILY.
  S2B/LowerRetype's peels take an integer parameter off when it sits in a top `ofInt` letOp. A parameter that enters PLAIN, as an
  integer constant inside the tuple the dispatcher is applied to (T's ONE-REGION offsets, PRICE-MUSL-DN-X86 §1), leaves the core
  `.app fix state` holding a free variable, so the kernel cannot decide its facts. These lemmas move such a core to its CLOSED
  twin, the tuple's integer constants zeroed (`zeroInts`, which descends through `pair` only), without evaluating the fix:
  - TypedS's checker, `Tm.wfB` and `Tm.fnOk` of `.app f a` equal the twin's: none of them reads an integer constant's value;
  - `Tm.ok2` is the twin's AND the compiler's range test of each constant zeroed (`intsInRange`): the one check that reads it;
  - `lower2T`'s table is the twin's. Its code is NOT: the constant's word moves (`lower2A` lowers it to `.imm [BitVec.ofInt 64 n]`).
  Each lemma names the twin through a hypothesis `zeroInts a = a0`, which a program's file proves by `rfl` on its small tuple.
  The fixture at the end is the family on a two-slot tuple, with the controls that show the range test load-bearing.
-/
import Brownfield.S2B.TypedS
import VIRC.Fragment
import VIRC.Fragment2
import VIRC.Lower2

namespace Brownfield.S2BL
open VIRC VIRL1 VIRL2

/-- Every integer constant of a tuple zeroed. It descends through `pair` only and keeps every other atom whole. -/
def zeroInts : Atom₂ → Atom₂
  | .var n => .var n
  | .const (.int _) => .const (.int 0)
  | .const (.bool b) => .const (.bool b)
  | .const .unit => .const .unit
  | .const (.cap p) => .const (.cap p)
  | .const (.bits w k) => .const (.bits w k)
  | .prim p as => .prim p as
  | .lam τ e => .lam τ e
  | .fix τ₁ τ₂ e => .fix τ₁ τ₂ e
  | .pair a₁ a₂ => .pair (zeroInts a₁) (zeroInts a₂)
  | .fst a => .fst a
  | .snd a => .snd a
  | .inl τ a => .inl τ a
  | .inr τ a => .inr τ a

/-- The compiler's range test (`inRange`, S2's C4) of each integer constant `zeroInts` zeroes: the same `pair` tree. -/
def intsInRange : Atom₂ → Bool
  | .var _ => true
  | .const (.int n) => inRange n
  | .const (.bool _) => true
  | .const .unit => true
  | .const (.cap _) => true
  | .const (.bits _ _) => true
  | .prim _ _ => true
  | .lam _ _ => true
  | .fix _ _ _ => true
  | .pair a₁ a₂ => intsInRange a₁ && intsInRange a₂
  | .fst _ => true
  | .snd _ => true
  | .inl _ _ => true
  | .inr _ _ => true

/-- TypedS's checker never reads an integer constant's value. -/
theorem checkA_zeroInts (Γ : Ctx S₂) : ∀ (a : Atom₂) (τ : Ty₂), S2BS.checkA Γ (zeroInts a) τ = S2BS.checkA Γ a τ
  | .var _, _ => rfl
  | .const (.int _), _ => rfl
  | .const (.bool _), _ => rfl
  | .const .unit, _ => rfl
  | .const (.cap _), _ => rfl
  | .const (.bits _ _), _ => rfl
  | .prim _ _, _ => rfl
  | .lam _ _, _ => rfl
  | .fix _ _ _, _ => rfl
  | .pair a₁ a₂, .prod τ₁ τ₂ => by
      show (S2BS.checkA Γ (zeroInts a₁) τ₁ && S2BS.checkA Γ (zeroInts a₂) τ₂) = (S2BS.checkA Γ a₁ τ₁ && S2BS.checkA Γ a₂ τ₂)
      rw [checkA_zeroInts Γ a₁ τ₁, checkA_zeroInts Γ a₂ τ₂]
  | .pair _ _, .base _ => rfl
  | .pair _ _, .arr _ _ => rfl
  | .pair _ _, .sum _ _ => rfl
  | .fst _, _ => rfl
  | .snd _, _ => rfl
  | .inl _ _, _ => rfl
  | .inr _ _, _ => rfl

/-- C2's closedness test never reads one. -/
theorem wfB_zeroInts (n : Nat) : ∀ a : Atom₂, Atom.wfB n (zeroInts a) = Atom.wfB n a
  | .var _ => rfl
  | .const (.int _) => rfl
  | .const (.bool _) => rfl
  | .const .unit => rfl
  | .const (.cap _) => rfl
  | .const (.bits _ _) => rfl
  | .prim _ _ => rfl
  | .lam _ _ => rfl
  | .fix _ _ _ => rfl
  | .pair a₁ a₂ => by
      show (Atom.wfB n (zeroInts a₁) && Atom.wfB n (zeroInts a₂)) = (Atom.wfB n a₁ && Atom.wfB n a₂)
      rw [wfB_zeroInts n a₁, wfB_zeroInts n a₂]
  | .fst _ => rfl
  | .snd _ => rfl
  | .inl _ _ => rfl
  | .inr _ _ => rfl

/-- C2's function-atom test never reads one. -/
theorem fnOk_zeroInts : ∀ a : Atom₂, Atom.fnOk (zeroInts a) = Atom.fnOk a
  | .var _ => rfl
  | .const (.int _) => rfl
  | .const (.bool _) => rfl
  | .const .unit => rfl
  | .const (.cap _) => rfl
  | .const (.bits _ _) => rfl
  | .prim _ _ => rfl
  | .lam _ _ => rfl
  | .fix _ _ _ => rfl
  | .pair a₁ a₂ => by
      show (Atom.fnOk (zeroInts a₁) && Atom.fnOk (zeroInts a₂)) = (Atom.fnOk a₁ && Atom.fnOk a₂)
      rw [fnOk_zeroInts a₁, fnOk_zeroInts a₂]
  | .fst _ => rfl
  | .snd _ => rfl
  | .inl _ _ => rfl
  | .inr _ _ => rfl

theorem band_swap (a b c d : Bool) : ((a && c) && (b && d)) = ((a && b) && (c && d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

/-- S2's constant-range test DOES read one: it is the twin's AND the range test of each constant zeroed. -/
theorem ok2_zeroInts : ∀ a : Atom₂, Atom.ok2 a = (Atom.ok2 (zeroInts a) && intsInRange a)
  | .var _ => rfl
  | .const (.int n) => by
      show inRange n = (inRange 0 && inRange n)
      rw [(by decide : inRange 0 = true), Bool.true_and]
  | .const (.bool _) => rfl
  | .const .unit => rfl
  | .const (.cap _) => rfl
  | .const (.bits _ _) => rfl
  | .prim _ _ => (Bool.and_true _).symm
  | .lam _ _ => (Bool.and_true _).symm
  | .fix _ _ _ => (Bool.and_true _).symm
  | .pair a₁ a₂ => by
      show (Atom.ok2 a₁ && Atom.ok2 a₂) =
        ((Atom.ok2 (zeroInts a₁) && Atom.ok2 (zeroInts a₂)) && (intsInRange a₁ && intsInRange a₂))
      rw [ok2_zeroInts a₁, ok2_zeroInts a₂]
      exact band_swap _ _ _ _
  | .fst _ => (Bool.and_true _).symm
  | .snd _ => (Bool.and_true _).symm
  | .inl _ _ => (Bool.and_true _).symm
  | .inr _ _ => (Bool.and_true _).symm

/-- The lowering's table never reads one (its code does: the word moves). -/
theorem lower2A_zeroInts_snd (Γ : Ctx S₂) : ∀ (a : Atom₂) (t : Table), (lower2A Γ (zeroInts a) t).2 = (lower2A Γ a t).2
  | .var _, _ => rfl
  | .const (.int _), _ => by simp only [zeroInts, lower2A]
  | .const (.bool _), _ => rfl
  | .const .unit, _ => rfl
  | .const (.cap _), _ => rfl
  | .const (.bits _ _), _ => rfl
  | .prim _ _, _ => rfl
  | .lam _ _, _ => rfl
  | .fix _ _ _, _ => rfl
  | .pair a₁ a₂, t => by
      show (lower2A Γ (zeroInts a₂) (lower2A Γ (zeroInts a₁) t).2).2 = (lower2A Γ a₂ (lower2A Γ a₁ t).2).2
      rw [lower2A_zeroInts_snd Γ a₂, lower2A_zeroInts_snd Γ a₁ t]
  | .fst _, _ => rfl
  | .snd _, _ => rfl
  | .inl _ _, _ => rfl
  | .inr _ _, _ => rfl

/-! ## The family at an application `.app f a`: the twin `a0` named by `zeroInts a = a0` -/

/-- The checker of `.app f a` is the twin's. -/
theorem checkT_app_irr {Γ : Ctx S₂} {Δ : List Bool} {f a a0 : Atom₂} {τ : Ty₂} (h : zeroInts a = a0) :
    S2BS.checkT Γ Δ (.app f a) τ = S2BS.checkT Γ Δ (.app f a0) τ := by
  have hfun : S2BS.checkA Γ a0 = S2BS.checkA Γ a := by
    subst h; funext τ'; exact checkA_zeroInts Γ a τ'
  first
  | (simp only [S2BS.checkT]; rw [hfun])
  | (rw [S2BS.checkT, S2BS.checkT, hfun])

theorem wfB_app_irr {n : Nat} {f a a0 : Atom₂} (h : zeroInts a = a0) : Tm.wfB n (.app f a) = Tm.wfB n (.app f a0) := by
  subst h
  show (Atom.wfB n f && Atom.wfB n a) = (Atom.wfB n f && Atom.wfB n (zeroInts a))
  rw [wfB_zeroInts]

theorem fnOk_app_irr {f a a0 : Atom₂} (h : zeroInts a = a0) : Tm.fnOk (.app f a) = Tm.fnOk (.app f a0) := by
  subst h
  show (Atom.fnOk f && Atom.fnOk a) = (Atom.fnOk f && Atom.fnOk (zeroInts a))
  rw [fnOk_zeroInts]

/-- S2's range test of `.app f a` is the twin's AND the range test of the constants zeroed. -/
theorem ok2_app_irr {f a a0 : Atom₂} (h : zeroInts a = a0) : Tm.ok2 (.app f a) = (Tm.ok2 (.app f a0) && intsInRange a) := by
  subst h
  show (Atom.ok2 f && Atom.ok2 a) = ((Atom.ok2 f && Atom.ok2 (zeroInts a)) && intsInRange a)
  rw [ok2_zeroInts a, Bool.and_assoc]

/-- The table `lower2T` builds for `.app f a` is the twin's. -/
theorem lower2T_app_irr_snd {Γ : Ctx S₂} {t : Table} {f a a0 : Atom₂} (h : zeroInts a = a0) :
    (lower2T Γ (.app f a) t).2 = (lower2T Γ (.app f a0) t).2 := by
  subst h
  show (lower2A Γ a (lower2A Γ f t).2).2 = (lower2A Γ (zeroInts a) (lower2A Γ f t).2).2
  rw [lower2A_zeroInts_snd]

/-! ## The fixture: the identity on a pair of integers, applied to a tuple holding one integer constant `x` -/

def fxFix : Atom₂ := .fix (.prod tint tint) (.prod tint tint) (.ret (.var 0))
def fxArg (x : Int) : Atom₂ := .pair (.const (.int x)) (.const (.int 0))
def fxIrr (x : Int) : Tm₂ := .app fxFix (fxArg x)

theorem fxArg_zero (x : Int) : zeroInts (fxArg x) = fxArg 0 := rfl

/-- The family at the fixture: the checker accepts it for EVERY x (the twin's fact, decided by the kernel). -/
theorem fx_check (x : Int) : S2BS.checkT [] [] (fxIrr x) (.prod tint tint) = true := by
  unfold fxIrr
  rw [checkT_app_irr (fxArg_zero x)]
  decide +kernel

theorem fx_wfB (x : Int) : Tm.wfB 0 (fxIrr x) = true := by
  unfold fxIrr
  rw [wfB_app_irr (fxArg_zero x)]
  decide +kernel

theorem fx_fnOk (x : Int) : Tm.fnOk (fxIrr x) = true := by
  unfold fxIrr
  rw [fnOk_app_irr (fxArg_zero x)]
  decide +kernel

/-- S2's range test at the fixture holds exactly when x is in range: the twin's fact, then x's test. -/
theorem fx_ok2 (x : Int) (hx : inRange x = true) : Tm.ok2 (fxIrr x) = true := by
  unfold fxIrr
  rw [ok2_app_irr (fxArg_zero x), (by decide +kernel : Tm.ok2 (.app fxFix (fxArg 0)) = true)]
  show (inRange x && inRange 0) = true
  rw [hx]
  all_goals decide

theorem fx_hT (x : Int) : (lower2T [] (fxIrr x) []).2 = (lower2T [] (fxIrr 0) []).2 := by
  unfold fxIrr
  rw [lower2T_app_irr_snd (fxArg_zero x)]

/-- CONTROL: the checker accepts the fixture at a constant OUT of range: it never reads the value. -/
theorem fx_check_big : S2BS.checkT [] [] (fxIrr (2 ^ 63)) (.prod tint tint) = true := by decide +kernel

/-- CONTROL: S2's range test REFUSES the fixture there, so `ok2_app_irr`'s conjunct `intsInRange a` is load-bearing. -/
theorem fx_ok2_big : Tm.ok2 (fxIrr (2 ^ 63)) = false := by decide +kernel

end Brownfield.S2BL

#print axioms Brownfield.S2BL.checkA_zeroInts
#print axioms Brownfield.S2BL.wfB_zeroInts
#print axioms Brownfield.S2BL.fnOk_zeroInts
#print axioms Brownfield.S2BL.ok2_zeroInts
#print axioms Brownfield.S2BL.lower2A_zeroInts_snd
#print axioms Brownfield.S2BL.checkT_app_irr
#print axioms Brownfield.S2BL.wfB_app_irr
#print axioms Brownfield.S2BL.fnOk_app_irr
#print axioms Brownfield.S2BL.ok2_app_irr
#print axioms Brownfield.S2BL.lower2T_app_irr_snd
#print axioms Brownfield.S2BL.fx_check
#print axioms Brownfield.S2BL.fx_wfB
#print axioms Brownfield.S2BL.fx_fnOk
#print axioms Brownfield.S2BL.fx_ok2
#print axioms Brownfield.S2BL.fx_hT
#print axioms Brownfield.S2BL.fx_check_big
#print axioms Brownfield.S2BL.fx_ok2_big
