/-
  BROWNFIELD, STATUS-vir row 474 (the brief's refuter pass, HIGH 3: "temporal safety is not given by `Triple`"; L2 reuses bases, so a
  stale cap can read a new region without faulting). For T's FIRST SUBSET the remedy is a CHECKED predicate on the lifted term, not a
  change to T's term (so `green` is not re-proved):

    `Tm.ft e`: every `letE` binds a `ret` (so no evaluation frame is ever pushed), and every `free` is followed only by further
    `free`s and then a `ret` (no `app`, `ite`, `case`, `alloc`, `load` or `store`).

  The kernel checks it, for every argument, on T's term for sum_copy, plant_R1 and plant_R2. Mutants built by hand from the
  shapes the predicate exists to refuse read `false`.
  The inference from `Tm.ft` to "no `alloc`, `load` or `store` follows a `free` in any L2 run, so no base is reused within a run" is
  NOT proved in this file. It was first stated as a paper argument, and it is now a theorem: `after_free` in TemporalRun.lean (every
  configuration reachable after a `free` step is a `ret` or another `free`, for any store), instantiated as `sum_after_free`.
  LIMIT: this covers T's first subset only, which has no calls, no malloc/free, and no escaping pointer (T REJECTS each of them). A
  subset with `free` before further work needs a non-reusing allocator or a ghost freed-set, which is a new object.
-/
import Brownfield.Lift

namespace Brownfield
open VIRC VIRL1 VIRL2

mutual
/-- Every function body inside an atom satisfies `Tm.ft`. -/
def Atom.ftA : Atom₂ → Bool
  | .var _ => true
  | .const _ => true
  | .prim _ as => Atom.ftL as
  | .lam _ e => Tm.ft e
  | .fix _ _ e => Tm.ft e
  | .pair a₁ a₂ => Atom.ftA a₁ && Atom.ftA a₂
  | .fst a => Atom.ftA a
  | .snd a => Atom.ftA a
  | .inl _ a => Atom.ftA a
  | .inr _ a => Atom.ftA a
def Atom.ftL : List Atom₂ → Bool
  | [] => true
  | a :: as => Atom.ftA a && Atom.ftL as
/-- Frees only in tail position: after a `free`, only `free`s and a `ret` (`Tm.chain`); every `letE` binds a `ret`. -/
def Tm.ft : Tm₂ → Bool
  | .ret a => Atom.ftA a
  | .letE _ (.ret a) e₂ => Atom.ftA a && Tm.ft e₂
  | .letE _ _ _ => false
  | .letOp .free as _ e => Atom.ftL as && Tm.chain e
  | .letOp _ as _ e => Atom.ftL as && Tm.ft e
  | .app a₁ a₂ => Atom.ftA a₁ && Atom.ftA a₂
  | .ite a e₁ e₂ => Atom.ftA a && Tm.ft e₁ && Tm.ft e₂
  | .case a e₁ e₂ => Atom.ftA a && Tm.ft e₁ && Tm.ft e₂
/-- What may follow a `free`: further `free`s, then a `ret`. -/
def Tm.chain : Tm₂ → Bool
  | .ret a => Atom.ftA a
  | .letOp .free as _ e => Atom.ftL as && Tm.chain e
  | _ => false
end

/-- Row 474, HIGH 3 for the first subset: T's term for each spike file satisfies `Tm.ft`, for every argument (kernel, by `rfl`). -/
theorem ft_sum (p n : Int) : Tm.ft (eSum p n) = true := rfl
theorem ft_R1 (p n : Int) : Tm.ft (eR1 p n) = true := rfl
theorem ft_R2 (p n : Int) : Tm.ft (eR2 p n) = true := rfl

/-! ## Mutants: the shapes `Tm.ft` exists to refuse each read `false` (the check can fail). -/
private def c0 : Atom₂ := .const (.int 0)
private def k0 : Atom₂ := .var 0

/-- M1, use after free: a `load` through the freed cap. -/
theorem ft_mut_uaf : Tm.ft (.letOp .free [k0] tunit (.letOp .load [.var 1, c0] tunit (.ret (.var 0)))) = false := rfl
/-- M2, reuse after free: an `alloc` after a `free` (the base-reuse shape the refuter named). -/
theorem ft_mut_realloc : Tm.ft (.letOp .free [k0] tunit (.letOp .alloc [c0] tunit (.ret (.var 0)))) = false := rfl
/-- M3, a jump after a free (the dispatcher could reach any block). -/
theorem ft_mut_jump : Tm.ft (.letOp .free [k0] tunit (.app (.var 1) c0)) = false := rfl
/-- M4, a frame pushed around a free: the `free` sits in tail position of the first part, and the second part runs after it. -/
theorem ft_mut_frame :
    Tm.ft (.letE tunit (.letOp .free [k0] tunit (.ret c0)) (.letOp .load [.var 1, c0] tunit (.ret (.var 0)))) = false := rfl
/-- M5, a use after free inside a function body (the predicate reaches under `fix`). -/
theorem ft_mut_body :
    Tm.ft (.app (.fix tunit tunit (.letOp .free [k0] tunit (.letOp .store [.var 1, c0, c0] tunit (.ret c0)))) c0) = false := rfl
/-- Control: the accepted shape (a free, then a free, then a `ret`) reads `true`. -/
theorem ft_ctrl : Tm.ft (.letOp .free [k0] tunit (.letOp .free [.var 1] tunit (.ret c0))) = true := rfl

end Brownfield

#print axioms Brownfield.ft_sum
#print axioms Brownfield.ft_R1
#print axioms Brownfield.ft_R2
#print axioms Brownfield.ft_mut_uaf
#print axioms Brownfield.ft_mut_frame
