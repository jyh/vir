/-
  STATUS-vir row 998 (PREDICTIONS-FN-CLOSED): A START STATE WITH WORDS BEHIND THE FIRST ENVIRONMENT, from one without. GENERIC: names no program.
  - `lower L k`: the layout L with env0 lower by k words; `lower_ok`: it is a layout, if ENV has k words free;
  - `behind L ws s`: the state s with the words ws written at the lower env0, and r12 there;
  - `driver_behind`: if s is a start state with the words ρ₀ at L, then `behind` is one with the words ρ₀ ++ xs at `lower L xs.length`. ENV is apart from the stack, the
    buffer, the control block and every live cell, by `Lay3.Ok`, so nothing else that a start state speaks of is written.
-/
import S3.Place3

namespace Brownfield.BH
open VIRC X86 S3

def lower (L : Lay3) (k : Nat) : Lay3 := { L with env0 := L.env0 - BitVec.ofNat 64 (8 * k) }

/-- Words f 0 … f (n − 1) from a, over a memory. -/
def putN (f : Nat → W) (a : W) (m : Mem) : Nat → Mem
  | 0 => m
  | n + 1 => (putN f a m n).writeN (a + BitVec.ofNat 64 (8 * n)) (f n) 8

def behind (L : Lay3) (ws : List W) (k : Nat) (s : Cpu) : Cpu :=
  { s with regs := s.regs.set .r12 (lower L k).env0, mem := putN (fun j => ws.getD j 0) (lower L k).env0 s.mem ws.length }

theorem putN_over (f : Nat → W) (a : W) (m : Mem) (b : W) : ∀ n, (∀ j, j < n → VIRBridge.Apart (a + BitVec.ofNat 64 (8 * j)) b) →
    (putN f a m n).readN b 8 = m.readN b 8
  | 0, _ => rfl
  | n + 1, h => by
    show ((putN f a m n).writeN _ _ 8).readN b 8 = _
    rw [VIRBridge.readN_writeN_apart _ _ _ _ (h n (by omega))]
    exact putN_over f a m b n (fun j hj => h j (by omega))

theorem putN_read (f : Nat → W) (a : W) (m : Mem) : ∀ n j, j < n →
    (∀ k l, k < n → l < n → k ≠ l → VIRBridge.Apart (a + BitVec.ofNat 64 (8 * k)) (a + BitVec.ofNat 64 (8 * l))) →
    (putN f a m n).readN (a + BitVec.ofNat 64 (8 * j)) 8 = f j
  | 0, _, hj, _ => absurd hj (Nat.not_lt_zero _)
  | n + 1, j, hj, h => by
    show ((putN f a m n).writeN _ _ 8).readN _ 8 = _
    by_cases hjn : j = n
    · subst hjn; exact VIRBridge.readN_writeN _ _ _
    · rw [VIRBridge.readN_writeN_apart _ _ _ _ (h n j (by omega) (by omega) (Ne.symm hjn))]
      exact putN_read f a m n j (by omega) (fun k l hk hl hkl => h k l (by omega) (by omega) hkl)

theorem add_toNat {a : W} {n : Nat} (h : a.toNat + n < 2 ^ 64) : (a + BitVec.ofNat 64 n).toNat = a.toNat + n := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

/-- The eight bytes of a lie in one set, those of b in another, and no byte is in both. -/
theorem apart_sets {P Q : W → Prop} (h : ∀ x, P x → ¬ Q x) {a b : W} (ha : ∀ i : Nat, i < 8 → P (a + BitVec.ofNat 64 i))
    (hb : ∀ i : Nat, i < 8 → Q (b + BitVec.ofNat 64 i)) : VIRBridge.Apart a b := fun i j hi hj e => h _ (ha i hi) (e ▸ hb j hj)

variable {L : Lay3} {k : Nat}

theorem lower_toNat (h : 8 * k ≤ L.env0.toNat) : (lower L k).env0.toNat = L.env0.toNat - 8 * k := by
  have := L.env0.isLt
  simp only [lower, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega

theorem lower_ok (hL : L.Ok) (h : 8 * k ≤ L.env0.toNat - L.envLo.toNat) : (lower L k).Ok := by
  have e : (lower L k).env0.toNat = L.env0.toNat - 8 * k := lower_toNat (by omega)
  have h1 := hL.env0_le_top
  have h2 := hL.envlo_le_env0
  exact { env_nowrap := hL.env_nowrap, stk_nowrap := hL.stk_nowrap, stk_lo_le := hL.stk_lo_le, env0_le_top := by rw [e]; show _ ≤ L.envTop.toNat; omega,
          envlo_le_env0 := by rw [e]; show L.envLo.toNat ≤ _; omega, buf_nowrap := hL.buf_nowrap, cb_nowrap := hL.cb_nowrap, env_stk := hL.env_stk, env_buf := hL.env_buf,
          env_cb := hL.env_cb, env_live := hL.env_live, stk_buf := hL.stk_buf, stk_cb := hL.stk_cb, stk_live := hL.stk_live, buf_cb := hL.buf_cb,
          buf_live := hL.buf_live, cb_live := hL.cb_live, live_sep := hL.live_sep }

/-- **driver_behind.** -/
theorem driver_behind {ρ₀ : List W} {wm : WMem} {s : Cpu} (hD : DriverCall L ρ₀ wm s) (hL : L.Ok) (xs : List W)
    (h : 8 * xs.length ≤ L.env0.toNat - L.envLo.toNat) : DriverCall (lower L xs.length) (ρ₀ ++ xs) wm (behind L (ρ₀ ++ xs) xs.length s) := by
  have h1 := hL.env0_le_top
  have h2 := hL.envlo_le_env0
  have hhi := hD.hi
  have ht := L.envTop.isLt
  have e : (lower L xs.length).env0.toNat = L.env0.toNat - 8 * xs.length := lower_toNat (by omega)
  have len : (ρ₀ ++ xs).length = ρ₀.length + xs.length := List.length_append
  -- the bytes of the written words are ENV's
  have env : ∀ j, j < (ρ₀ ++ xs).length → ∀ i : Nat, i < 8 →
      inEnv L ((lower L xs.length).env0 + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 i) := by
    intro j hj i hi
    have e1 := add_toNat (a := (lower L xs.length).env0) (n := 8 * j) (by omega)
    have e2 := add_toNat (a := (lower L xs.length).env0 + BitVec.ofNat 64 (8 * j)) (n := i) (by omega)
    constructor <;> omega
  have over : ∀ {Q : W → Prop} {b : W}, (∀ x, inEnv L x → ¬ Q x) → (∀ i : Nat, i < 8 → Q (b + BitVec.ofNat 64 i)) →
      (behind L (ρ₀ ++ xs) xs.length s).mem.readN b 8 = s.mem.readN b 8 := fun hQ hb =>
    putN_over _ _ _ _ _ (fun j hj => apart_sets hQ (env j hj) hb)
  have cb : ∀ n : Nat, n + 8 ≤ 32 → ∀ i : Nat, i < 8 → inCb L (L.cb + BitVec.ofNat 64 n + BitVec.ofNat 64 i) := fun n hn i hi =>
    ⟨n + i, by omega, by rw [BitVec.add_assoc, ← BitVec.ofNat_add]⟩
  exact {
    stopped := hD.stopped
    r14 := hD.r14
    rbx := hD.rbx
    r12 := rfl
    rsp := hD.rsp
    ret := (over (b := L.rsp0) hL.env_stk (fun i hi => by
      have e1 := add_toNat (a := L.rsp0) (n := i) (by have := hL.stk_nowrap; omega)
      have := hL.stk_lo_le
      constructor <;> omega)).trans hD.ret
    cb16 := (over hL.env_cb (cb 16 (by omega))).trans hD.cb16
    cb24 := (over hL.env_cb (cb 24 (by omega))).trans hD.cb24
    rep := fun a ha => (over hL.env_live (fun i hi => ⟨a, ha, i, hi, rfl⟩)).trans (hD.rep a ha)
    words := fun j hj => by
      refine (putN_read _ _ _ _ j hj (fun p q hp hq hpq i i' hi hi' he => ?_)).trans ?_
      · have e1 := add_toNat (a := (lower L xs.length).env0) (n := 8 * p) (by omega)
        have e2 := add_toNat (a := (lower L xs.length).env0 + BitVec.ofNat 64 (8 * p)) (n := i) (by omega)
        have e3 := add_toNat (a := (lower L xs.length).env0) (n := 8 * q) (by omega)
        have e4 := add_toNat (a := (lower L xs.length).env0 + BitVec.ofNat 64 (8 * q)) (n := i') (by omega)
        have := congrArg BitVec.toNat he
        omega
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    hi := by rw [e, len]; show _ ≤ L.envTop.toNat; omega
    stk := hD.stk }

end Brownfield.BH

#print axioms Brownfield.BH.lower_ok
#print axioms Brownfield.BH.driver_behind
