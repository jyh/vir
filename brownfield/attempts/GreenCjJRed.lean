/-
  row 1048 S1: the reds for Brownfield/GreenCjJ.lean (PREDICTIONS-CJSON-S1, SR1 to SR4), written BEFORE either file is built. Each declaration must be REFUSED, with one error.
-/
import Brownfield.GreenCjJ

namespace Brownfield.CJV
open VIRC VIRL1 VIRL2
open Brownfield.SL (not_dec_true)
open Brownfield.SU (dec_false)
open Brownfield.CJM (region)

section
variable (p : Int) (L : Nat) (Q : Atom₂ → Assn) (w j : Int) (b1 b2 b3 b4 : Bool) (g : Int → Int)

-- SR1: block 3 without the byte fact: the poison test cannot be passed.
theorem c3_noByte (hj0 : 0 ≤ j) (hjL : j < (L : Int))
    (H4 : TC p L Q 4 w j b1 b2 b3 b4 g) (H47 : TC p L Q 47 w j b1 b2 b3 b4 g) : TC p L Q 3 w j b1 b2 b3 b4 g := by
  unfold TC; refine goC 3 rfl rfl rfl ?_; vrunVJ FatC_subst
  refine ite_cases rfl rfl (fun _ => jC H4 rfl rfl) (fun _ => jC H47 rfl rfl)

-- SR2: block 47 without the bound on the write index: the store cannot be passed.
theorem c47_noBound (hw0 : 0 ≤ w) (H : TC p L Q 48 w j b1 b2 b3 b4 (Function.update g (p + w) 0)) : TC p L Q 47 w j b1 b2 b3 b4 g := by
  unfold TC; refine goC 47 rfl rfl rfl ?_; vrunVJ FatC_subst
  exact jC H rfl rfl

end

-- SR3: the last NUL is a store: without it the buffer is not the SPEC's.
example : cur [32, 97] [97] = region [32, 97] [97] := by decide

-- SR4: the post is read at every cell (the closing brace behind the NUL claimed cleared).
example : CJR.endCells 10 (runIR 8000 (.run (lowerT (eCl 0)) [] [], CJR.wst1 CJW.jsonD3)) =
    some [some 123, some 34, some 97, some 34, some 58, some 49, some 125, some 0, some 0, some 0] := by
  rw [post_D3]; decide +kernel

end Brownfield.CJV
