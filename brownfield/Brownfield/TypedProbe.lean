/-
  STATUS-vir row 517, stage A (PREDICTIONS-TYPED-PROBE): one memory-free probe meets `compile_x86`'s source side.
  T with `--no-default` emits `tl_u32_add_nd` (TL_u32_add_nd.lean): `uint32_t u32_add(uint32_t a) { return a + 1u; }`, its
  dispatcher with no canonical-fault default. The AGENT writes the lift `eU a` with ⊢₂ annotations. The kernel checks, for every a:
  - that it lowers exactly to T's term;
  - that it is typed (`hty`);
  - `Fragment.ok` (`hw`, `hf`), and `Tm.ok2` at in-range a (`hok`);
  - a `Triple` from `emp`: the answer is `bits 32` of a + 1, mod 2^32, as C's unsigned add.
-/
import Brownfield.KM3
import Brownfield.TLGreen
import Brownfield.TL_u32_add_nd

namespace Brownfield
open VIRC VIRL1 VIRL2

/-! TP4: T's flag removed row 515's obstacle. -/
theorem cha_u32_add_nd (a : Int) : constHeadApp (tl_u32_add_nd a) = false := rfl

/-! TP5: the agent's lift, with ⊢₂ annotations. -/
abbrev b32T : Ty₂ := .base (.bits .w32)
/-- The dispatcher's argument: pair(tag, state), the state (a, slot a.addr, tail). -/
abbrev τU : Ty₂ := .prod VIRL2.tint (.prod b32T (.prod b32T VIRL2.tint))

def DU : Tm₂ :=
  .letOp (.m (.bin .add .w32)) [.fst (.snd (.var 0)), .const (.bits .w32 (BitVec.ofNat Width.w32.n 1))] b32T (.ret (.var 0))

def eU (a : Int) : Tm₂ :=
  .letOp (.m (.ofInt .w32)) [.const (.int a)] b32T
    (.app (.fix τU b32T DU) (.pair (.const (.int 0)) (.pair (.var 0)
      (.pair (.const (.bits .w32 (BitVec.ofNat Width.w32.n 0))) (.const (.int 0))))))

/-- The lift lands exactly on T's term, for every a: it changes annotations only. -/
theorem lift_eU (a : Int) : lowerT (eU a) = tl_u32_add_nd a := rfl

theorem me_nil : Mask.empty [] := fun n => by simp
theorem me_cons {Δ : List Bool} (h : Mask.empty Δ) : Mask.empty (false :: Δ) := fun n => by
  cases n with
  | zero => simp
  | succ n => simpa using h n

/-- `hty`: the agent's lift is typed at ⊢₂, for every a. -/
theorem eU_typed (a : Int) : HasType₂ ([] : Ctx S₂) [] (eU a) b32T :=
  .mop (.cons .int .nil)
    (.app (me_cons me_nil)
      (.fix (Δ := [false, false, false]) (by decide) (by decide) (me_cons (me_cons (me_cons me_nil))) rfl
        (.mop (.cons (.fst (.snd (.var rfl (by decide)))) (.cons .bits .nil))
          (.ret (me_cons (me_cons (me_cons (me_cons me_nil)))) (.var rfl (by decide)))))
      (.pair .int (.pair (.var rfl (by decide)) (.pair .bits .int))))

/-- `hw` and `hf`: C2's checked predicate, for every a. -/
theorem eU_frag (a : Int) : Fragment.ok (eU a) = true := rfl
theorem eU_wf (a : Int) : Tm.wfB 0 (eU a) = true := ((Bool.and_eq_true _ _).mp (eU_frag a)).1
theorem eU_fn (a : Int) : Tm.fnOk (eU a) = true := ((Bool.and_eq_true _ _).mp (eU_frag a)).2

/-- `hok`: S2's predicate, at every in-range a. -/
theorem eU_ok2 (a : Int) (h : inRange a = true) : Tm.ok2 (eU a) = true := by
  have e : Tm.ok2 (eU a) = (inRange a && true && true) := rfl
  rw [e, h]; rfl

/-- So stage S1 compiles the agent's lift to exactly T's term. -/
theorem s1_eU (a : Int) : compileS1 (eU a) = some (tl_u32_add_nd a) := by
  simp [compileS1, eU_frag, lift_eU]

/-! TP6: the Triple, C's spec. -/

/-- One `app` of a closed `fix`, for any body. -/
theorem app_fix_rule_gen {P : Assn} {τ₁ τ₂ : Ty₂} {D : Tm₂} {a v : Atom₂} {Q : Atom₂ → Assn} (hv : Atom.eval a = some v)
    (h : Triple P ((D.subst 0 v).subst 0 (.fix τ₁ τ₂ D)) Q) : Triple P (.app (.fix τ₁ τ₂ D) a) Q :=
  pure_step_rule (.appFix (τ₁ := τ₁) (τ₂ := τ₂) (e := D) rfl hv)
    (det_app (.appFix (τ₁ := τ₁) (τ₂ := τ₂) (e := D) rfl hv)) h

/-- `add i32` (flagless): `bin add 32` is the BitVec sum. -/
theorem binAdd32 (x y : BitVec 32) : (MOp.bin .add .w32).apply [.bits .w32 x, .bits .w32 y] = some (.bits .w32 (x + y)) := rfl

-- The library's one auto-bound name, exempted where it stands (PREDICTIONS-AUTOIMPLICIT, build B): the bare `emp` below is a
-- bound `{emp : Assn}`, the statement as recorded (RESULTS-TYPED-PROBE Add. 2); `eU_triple_emp` (TypedLand) is the instance.
set_option autoImplicit true in
theorem eU_triple (a : Int) :
    Triple emp (eU a) (fun v σ => v = .const (.bits .w32 (BitVec.ofInt 32 a + 1 : BitVec 32)) ∧ emp σ) := by
  unfold eU
  refine mopR (vs := [.const (.int a)]) (c := .bits .w32 (BitVec.ofInt 32 a)) rfl
    (by rw [constsOf_one, Option.bind_some]; exact ofIntW .w32 a) ?_
  simp only [DU, Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub,
    Nat.reduceEqDiff]
  refine app_fix_rule_gen rfl ?_
  simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff]
  refine mopR (vs := [.const (.bits .w32 (BitVec.ofInt 32 a)), .const (.bits .w32 (BitVec.ofNat Width.w32.n 1))])
    (c := .bits .w32 (BitVec.ofInt 32 a + 1 : BitVec 32)) rfl
    (by rw [constsOf_two, Option.bind_some]; exact binAdd32 _ _) ?_
  simp only [Tm.subst, Atom.subst, Atom.substL, ↓reduceIte, Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reduceEqDiff]
  exact ret_rule' rfl (fun σ hσ => ⟨rfl, hσ⟩)

/-- The consistency check: row 515's theorem applies to the typed lift and agrees with TP4. -/
theorem eU_cha (a : Int) : constHeadApp (lowerT (eU a)) = false := typedT_cha (eU_typed a)

end Brownfield

#print axioms Brownfield.cha_u32_add_nd
#print axioms Brownfield.lift_eU
#print axioms Brownfield.eU_typed
#print axioms Brownfield.eU_wf
#print axioms Brownfield.eU_fn
#print axioms Brownfield.eU_ok2
#print axioms Brownfield.s1_eU
#print axioms Brownfield.eU_triple
#print axioms Brownfield.eU_cha
