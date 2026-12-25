/-
  STATUS-vir row 792 S1 (PREDICTIONS-CARES-WHOLE-S1): a load or a store on a region that is NOT first in a right-nested (infixr)
  precondition of three or four regions. Generic; names no program.
  `ldL` (the first region), `ldR` and `stR` (the right of a TOP-LEVEL `∗`) step a two-region precondition. In `A ∗ (B ∗ (C ∗ D))`
  the top-level right side is itself a `∗`, so a memory op on B, C or D matches none of them and the stepper stops.
  - `ldF`/`stF`: a load or store on the FIRST region of `RegionAt p n g ∗ F`, the precondition reached and left again through
    two assertion maps (the focus);
  - `ldM`/`stM`: the SECOND region, `A ∗ (RegionAt p n g ∗ R)` (R any assertion);
  - `st3`: the THIRD, `A ∗ (B ∗ (RegionAt p n g ∗ R))`;
  - `st4`: the LAST of four, `A ∗ (B ∗ (C ∗ RegionAt p n g))`;
  - `vstepVW`/`vrunVW`: `vstepVJ`, then these four.
  Only the shapes a smoke test exercises are here (no load from a third or fourth region).
-/
import Brownfield.S2B.StepJ
import VIRL2.OwnAll

namespace Brownfield
open VIRC VIRL1 VIRL2

theorem ldF {P : Assn} {p : Int} {n : Nat} {f : Int → Int} {F : Assn} {as : List Atom₂} {τ : Ty₂} {e : Tm₂}
    {Q : Atom₂ → Assn} {j : Int} (hin : ∀ σ, P σ → (RegionAt p n f ∗ F) σ)
    (hout : ∀ σ, (RegionAt p n f ∗ F) σ → P σ)
    (hvs : Atom.evalL as = some [.const (.cap p), .const (.int j)]) (hj : 0 ≤ j ∧ j < n)
    (hk : Triple P (e.subst 0 (.const (.int (f (p + j))))) Q) :
    Triple P (.letOp .load as τ e) Q :=
  pre_conseq hin (ldL hvs hj (pre_conseq hout hk))

theorem stF {P P' : Assn} {p : Int} {n : Nat} {g : Int → Int} {F : Assn} {as : List Atom₂} {τ : Ty₂} {e : Tm₂}
    {Q : Atom₂ → Assn} {j w : Int} (hin : ∀ σ, P σ → (RegionAt p n g ∗ F) σ)
    (hout : ∀ σ, (RegionAt p n (Function.update g (p + j) w) ∗ F) σ → P' σ)
    (hvs : Atom.evalL as = some [.const (.cap p), .const (.int j), .const (.int w)]) (hj : 0 ≤ j ∧ j < n)
    (hk : Triple P' (e.subst 0 (.const (.cap p))) Q) :
    Triple P (.letOp .store as τ e) Q :=
  pre_conseq (fun σ h => sep_comm (hin σ h)) (stR hvs hj (pre_conseq (fun σ h => hout σ (sep_comm h)) hk))

theorem ldM {A R : Assn} {p : Int} {n : Nat} {f : Int → Int} {as : List Atom₂} {τ : Ty₂} {e : Tm₂} {Q : Atom₂ → Assn}
    {j : Int} (hvs : Atom.evalL as = some [.const (.cap p), .const (.int j)]) (hj : 0 ≤ j ∧ j < n)
    (hk : Triple (A ∗ (RegionAt p n f ∗ R)) (e.subst 0 (.const (.int (f (p + j))))) Q) :
    Triple (A ∗ (RegionAt p n f ∗ R)) (.letOp .load as τ e) Q :=
  ldF (F := A ∗ R) (fun _ h => sep_swap h) (fun _ h => sep_swap h) hvs hj hk

theorem stM {A R : Assn} {p : Int} {n : Nat} {g : Int → Int} {as : List Atom₂} {τ : Ty₂} {e : Tm₂} {Q : Atom₂ → Assn}
    {j w : Int} (hvs : Atom.evalL as = some [.const (.cap p), .const (.int j), .const (.int w)]) (hj : 0 ≤ j ∧ j < n)
    (hk : Triple (A ∗ (RegionAt p n (Function.update g (p + j) w) ∗ R)) (e.subst 0 (.const (.cap p))) Q) :
    Triple (A ∗ (RegionAt p n g ∗ R)) (.letOp .store as τ e) Q :=
  stF (F := A ∗ R) (fun _ h => sep_swap h) (fun _ h => sep_swap h) hvs hj hk

theorem st3 {A B R : Assn} {p : Int} {n : Nat} {g : Int → Int} {as : List Atom₂} {τ : Ty₂} {e : Tm₂}
    {Q : Atom₂ → Assn} {j w : Int}
    (hvs : Atom.evalL as = some [.const (.cap p), .const (.int j), .const (.int w)]) (hj : 0 ≤ j ∧ j < n)
    (hk : Triple (A ∗ (B ∗ (RegionAt p n (Function.update g (p + j) w) ∗ R))) (e.subst 0 (.const (.cap p))) Q) :
    Triple (A ∗ (B ∗ (RegionAt p n g ∗ R))) (.letOp .store as τ e) Q :=
  stF (F := A ∗ (B ∗ R))
    (fun _ h => sep_swap (sep_mono (fun _ h => h) (fun _ h => sep_swap h) h))
    (fun _ h => sep_mono (fun _ h => h) (fun _ h => sep_swap h) (sep_swap h)) hvs hj hk

theorem st4 {A B C : Assn} {p : Int} {n : Nat} {g : Int → Int} {as : List Atom₂} {τ : Ty₂} {e : Tm₂}
    {Q : Atom₂ → Assn} {j w : Int}
    (hvs : Atom.evalL as = some [.const (.cap p), .const (.int j), .const (.int w)]) (hj : 0 ≤ j ∧ j < n)
    (hk : Triple (A ∗ (B ∗ (C ∗ RegionAt p n (Function.update g (p + j) w)))) (e.subst 0 (.const (.cap p))) Q) :
    Triple (A ∗ (B ∗ (C ∗ RegionAt p n g))) (.letOp .store as τ e) Q :=
  pre_conseq (fun _ h => sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h) (fun _ h => sep_comm h) h) h)
    (st3 hvs hj (pre_conseq
      (fun _ h => sep_mono (fun _ h => h) (fun _ h => sep_mono (fun _ h => h) (fun _ h => sep_comm h) h) h) hk))

macro "vstepVW" : tactic => `(tactic| first
  | vstepVJ
  | (refine Brownfield.ldM rfl ⟨?_, ?_⟩ ?_; omega; omega)
  | (refine Brownfield.stM rfl ⟨?_, ?_⟩ ?_; omega; omega)
  | (refine Brownfield.st3 rfl ⟨?_, ?_⟩ ?_; omega; omega)
  | (refine Brownfield.st4 rfl ⟨?_, ?_⟩ ?_; omega; omega))

syntax "vrunVW " ident : tactic
macro_rules
  | `(tactic| vrunVW $h) => `(tactic| ((try vnorm $h); repeat (any_goals (vstepVW; try vnorm $h))))

end Brownfield
