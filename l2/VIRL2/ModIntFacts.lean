/-
  O95, the fixed-width modular layer (OBJECT-MODINT §2–§3, §6), Lean arm. M1, part 2: what the layer's operators DO.
  - `MOp.apply_total`: a §2 operator, at arguments of its argument types, answers a constant of its result type. It never faults
    (ERRATA-MODINT E2: "a theorem, not a reading").
  - `Chk.ap_eq_none_iff`: a §3 operator faults EXACTLY at its stated condition (OBJECT-MODINT §6: each needs a positive and a
    negative witness; the iff gives both directions for every operator at every width).
-/
import VIRL2.Sig2
import Mathlib.Tactic.Common

namespace VIRL2

theorem Const.asBits_self (w : Width) (k : BitVec w.n) : (Const.bits w k).asBits w = some k := by
  simp [Const.asBits]

theorem Const.asBits_of_ty {c : Const} {w : Width} (h : c.ty = .bits w) : ∃ k, c = .bits w k := by
  cases c with
  | bits w' k =>
    simp only [Const.ty, BTy.bits.injEq] at h
    subst h
    exact ⟨k, rfl⟩
  | _ => simp [Const.ty] at h

theorem Const.asBits_of_ty' {c : Const} {w : Width} (h : c.ty = .bits w) : ∃ k, c.asBits w = some k := by
  obtain ⟨k, rfl⟩ := Const.asBits_of_ty h
  exact ⟨k, Const.asBits_self w k⟩

theorem Const.int_of_ty {c : Const} (h : c.ty = .int) : ∃ z, c = .int z := by
  cases c with
  | int z => exact ⟨z, rfl⟩
  | _ => simp [Const.ty] at h

/-- Whatever a layer operator answers has the operator's result type (preservation's case for `Op.m`). -/
theorem MOp.apply_ty {q : MOp} {cs : List Const} {c : Const} (h : q.apply cs = some c) : c.ty = q.res := by
  unfold MOp.apply at h
  split at h <;> simp_all [MOp.res, Const.ty, Option.bind_eq_some_iff]
  all_goals aesop (add norm simp [Const.ty, MOp.res])

/-- §2's operators never fault: at arguments of the argument types, the answer is a constant of the result type. -/
theorem MOp.apply_total {q : MOp} (hq : q.total = true) {cs : List Const} (h : cs.map Const.ty = q.args) :
    ∃ c, q.apply cs = some c ∧ c.ty = q.res := by
  cases q with
  | chk o w => simp [MOp.total] at hq
  | bin o w =>
    rcases cs with _ | ⟨c₁, _ | ⟨c₂, _ | ⟨_, _⟩⟩⟩ <;> simp [MOp.args] at h
    obtain ⟨k₁, rfl⟩ := Const.asBits_of_ty h.1
    obtain ⟨k₂, rfl⟩ := Const.asBits_of_ty h.2
    simp [MOp.apply, Const.asBits_self, MOp.res, Const.ty]
  | cmp o w =>
    rcases cs with _ | ⟨c₁, _ | ⟨c₂, _ | ⟨_, _⟩⟩⟩ <;> simp [MOp.args] at h
    obtain ⟨k₁, rfl⟩ := Const.asBits_of_ty h.1
    obtain ⟨k₂, rfl⟩ := Const.asBits_of_ty h.2
    simp [MOp.apply, Const.asBits_self, MOp.res, Const.ty]
  | un o w =>
    rcases cs with _ | ⟨c, _ | ⟨_, _⟩⟩ <;> simp [MOp.args] at h
    obtain ⟨k, rfl⟩ := Const.asBits_of_ty h
    simp [MOp.apply, Const.asBits_self, MOp.res, Const.ty]
  | zext p =>
    rcases cs with _ | ⟨c, _ | ⟨_, _⟩⟩ <;> simp [MOp.args] at h
    obtain ⟨k, rfl⟩ := Const.asBits_of_ty h
    simp [MOp.apply, Const.asBits_self, MOp.res, Const.ty]
  | sext p =>
    rcases cs with _ | ⟨c, _ | ⟨_, _⟩⟩ <;> simp [MOp.args] at h
    obtain ⟨k, rfl⟩ := Const.asBits_of_ty h
    simp [MOp.apply, Const.asBits_self, MOp.res, Const.ty]
  | trunc p =>
    rcases cs with _ | ⟨c, _ | ⟨_, _⟩⟩ <;> simp [MOp.args] at h
    obtain ⟨k, rfl⟩ := Const.asBits_of_ty h
    simp [MOp.apply, Const.asBits_self, MOp.res, Const.ty]
  | ofInt w =>
    rcases cs with _ | ⟨c, _ | ⟨_, _⟩⟩ <;> simp [MOp.args] at h
    obtain ⟨z, rfl⟩ := Const.int_of_ty h
    simp [MOp.apply, MOp.res, Const.ty]
  | toIntS w =>
    rcases cs with _ | ⟨c, _ | ⟨_, _⟩⟩ <;> simp [MOp.args] at h
    obtain ⟨k, rfl⟩ := Const.asBits_of_ty h
    simp [MOp.apply, Const.asBits_self, MOp.res, Const.ty]
  | toIntU v =>
    rcases cs with _ | ⟨c, _ | ⟨_, _⟩⟩ <;> simp [MOp.args] at h
    obtain ⟨k, rfl⟩ := Const.asBits_of_ty h
    simp [MOp.apply, Const.asBits_self, MOp.res, Const.ty]

/-- §3's fault conditions, exactly: each operator answers `none` iff its stated condition holds. -/
theorem Chk.ap_eq_none_iff {n : Nat} (o : Chk) (a b : BitVec n) :
    o.ap a b = none ↔
      match o with
      | .shl | .lshr | .ashr => n ≤ b.toNat
      | .udiv | .urem => b = 0
      | .sdiv | .srem => b = 0 ∨ (a = BitVec.intMin n ∧ b = BitVec.allOnes n)
      | .addNsw => fitsS n (a.toInt + b.toInt) = false
      | .subNsw => fitsS n (a.toInt - b.toInt) = false
      | .mulNsw => fitsS n (a.toInt * b.toInt) = false
      | .addNuw => 2 ^ n ≤ a.toNat + b.toNat
      | .subNuw => a.toNat < b.toNat
      | .mulNuw => 2 ^ n ≤ a.toNat * b.toNat := by
  cases o <;> simp [Chk.ap, sdivBad] <;> (try omega) <;>
    first | exact Classical.or_iff_not_imp_left.symm | exact or_iff_not_imp_left.symm | tauto

/-- The total/faulting split is exactly §2 vs §3. -/
theorem MOp.total_iff (q : MOp) : q.total = false ↔ ∃ o w, q = .chk o w := by
  cases q <;> simp [MOp.total]

end VIRL2
