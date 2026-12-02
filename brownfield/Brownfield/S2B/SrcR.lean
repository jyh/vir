/-
  STATUS-vir row 573 stage 2 (PREDICTIONS-S2B-SRC-A): R-STEP. GENERIC rules for `SrcInRange` along READ-ONLY steps (pure steps,
  layer operators and loads: none of them changes the store). A configuration whose head is in range and which steps only to
  one successor is in range from there on when that successor is. A load's continuation is proved for EVERY loaded int, so no
  region fact is needed. The dispatcher rules are Stepper.lean's `dispatch`/`enter`, with the same induction. No program is named
  here. `SrcInRange` is the one compile_refines_noovf's B copy (NoOvfSrcB) names.
-/
import Brownfield.S2B.NoOvfSrcB
import Brownfield.Stepper

namespace Brownfield.SR
open VIRC VIRL1 VIRL2 Brownfield

/-! ## The generic rule and its instances -/

theorem srcR_succ {c c' : Config} (h : SrcInRange c) (hs : Step₂ c c') : SrcInRange c' :=
  fun S hS => h S (.step hs hS)

/-- One deterministic step: an in-range head, and a successor in range from there on. -/
theorem srcR_det {e e' : Tm₂} {σ : Store} (hh : Tm.HeadInR e) (hdet : ∀ c, Step₂ (e, σ) c → c = (e', σ))
    (h : SrcInRange (e', σ)) : SrcInRange (e, σ) := by
  intro S hS
  cases hS with
  | refl => exact hh
  | step h₁ h₂ => rw [hdet _ h₁] at h₂; exact h S h₂

theorem srcR_ret {a : Atom₂} {σ : Store} (hh : Atom.InR₂ a) : SrcInRange (.ret a, σ) := by
  intro S hS
  cases hS with
  | refl => exact hh
  | step h₁ _ => exact absurd h₁ no_step_ret

theorem srcR_ite_true {a : Atom₂} {e₁ e₂ : Tm₂} {σ : Store} {c : Const}
    (ha : Atom.eval a = some (.const c)) (hb : S₂.toBool c = some true) (hh : Atom.InR₂ a)
    (h : SrcInRange (e₁, σ)) : SrcInRange (.ite a e₁ e₂, σ) :=
  srcR_det hh (det_ite (.iteT ha hb) σ) h

theorem srcR_ite_false {a : Atom₂} {e₁ e₂ : Tm₂} {σ : Store} {c : Const}
    (ha : Atom.eval a = some (.const c)) (hb : S₂.toBool c = some false) (hh : Atom.InR₂ a)
    (h : SrcInRange (e₂, σ)) : SrcInRange (.ite a e₁ e₂, σ) :=
  srcR_det hh (det_ite (.iteF ha hb) σ) h

theorem srcR_letRet {τ : Ty₂} {a v : Atom₂} {e₂ : Tm₂} {σ : Store} (ha : Atom.eval a = some v)
    (hh : Atom.InR₂ a) (h : SrcInRange (e₂.subst 0 v, σ)) : SrcInRange (.letE τ (.ret a) e₂, σ) :=
  srcR_det hh (det_letRet (.letRet ha) σ) h

/-- An operator step is determined by its arguments' values and `opStep`. -/
theorem det_op {o : Op} {as : List Atom₂} {τ : Ty₂} {e : Tm₂} {σ σ' : Store} {vs : List Atom₂} {v : Atom₂}
    (hvs : Atom.evalL as = some vs) (hop : opStep o vs σ = some (v, σ')) :
    ∀ c, Step₂ (.letOp o as τ e, σ) c → c = (e.subst 0 v, σ') := by
  intro c h
  cases h with
  | pure h' => cases h'
  | op hvs' hop' =>
    rw [hvs] at hvs'; cases hvs'
    rw [hop] at hop'; cases hop'; rfl

/-- A layer operator: the store is unchanged and the continuation runs on the computed constant. -/
theorem srcR_mop {q : MOp} {as : List Atom₂} {τ : Ty₂} {e : Tm₂} {σ : Store} {vs : List Atom₂} {c : Const}
    (hvs : Atom.evalL as = some vs) (hq : (VIRL1.constsOf vs).bind q.apply = some c)
    (hh : Atom.InRL₂ as) (h : SrcInRange (e.subst 0 (.const c), σ)) :
    SrcInRange (.letOp (.m q) as τ e, σ) :=
  srcR_det hh (det_op hvs (by simp [opStep, hq])) h

/-- A VALUE-ERASING POLICY: operators whose bits result no int bound and no branch reads. These are the data path of a checksum
    (xor, and, a shift, zero-extension, a narrow `ofInt`). They are NOT the counter's add/sub, any comparison, `toIntS`, or a
    64-bit `ofInt`. bf-219/223's profiles: carrying the exact data value made each step's term grow with the rounds. -/
def genOk : MOp → Bool
  | .bin .xor _ => true
  | .bin .and _ => true
  | .chk .lshr _ => true
  | .zext _ => true
  | .ofInt .w8 => true
  | .ofInt .w32 => true
  | _ => false

/-- `srcR_mop` with its continuation proved for EVERY bits constant, under the policy: the data value is erased. -/
theorem srcR_mopB {q : MOp} {as : List Atom₂} {τ : Ty₂} {e : Tm₂} {σ : Store} {vs : List Atom₂} {w : Width}
    {x : BitVec w.n} (_hg : genOk q = true) (hvs : Atom.evalL as = some vs)
    (hq : (VIRL1.constsOf vs).bind q.apply = some (.bits w x)) (hh : Atom.InRL₂ as)
    (h : ∀ y : BitVec w.n, SrcInRange (e.subst 0 (.const (.bits w y)), σ)) :
    SrcInRange (.letOp (.m q) as τ e, σ) :=
  srcR_mop hvs hq hh (h x)

/-- A load: the store is unchanged and the continuation runs on SOME int; it is proved for every one. -/
theorem srcR_ld {as : List Atom₂} {τ : Ty₂} {e : Tm₂} {σ : Store} {p j : Int}
    (hvs : Atom.evalL as = some [.const (.cap p), .const (.int j)]) (hh : Atom.InRL₂ as)
    (h : ∀ n : Int, SrcInRange (e.subst 0 (.const (.int n)), σ)) : SrcInRange (.letOp .load as τ e, σ) := by
  intro S hS
  cases hS with
  | refl => exact hh
  | step h₁ h₂ =>
    cases h₁ with
    | pure h' => cases h'
    | op hvs' hop =>
      rw [hvs] at hvs'; cases hvs'
      simp only [opStep, Option.map_eq_some_iff, Prod.mk.injEq] at hop
      obtain ⟨n, -, rfl, rfl⟩ := hop
      exact h n S h₂

/-- An application of a fix atom is in range when its argument is (a `fix` atom evaluates nothing). -/
theorem appInR {τ₁ τ₂ : Ty₂} {e : Tm₂} {a : Atom₂} (hA : Atom.InR₂ a) : Tm.HeadInR (.app (.fix τ₁ τ₂ e) a) :=
  (And.intro trivial hA : Atom.InR₂ (.fix τ₁ τ₂ e) ∧ Atom.InR₂ a)

/-- Two arguments with the same value make the same jump (`jump_congr`'s twin). -/
theorem jumpR {e : Tm₂} {a a' v : Atom₂} {σ : Store}
    (h : SrcInRange (.app (.fix tunit tunit e) a', σ)) (ha : Atom.eval a = some v) (ha' : Atom.eval a' = some v)
    (hA : Atom.InR₂ a) : SrcInRange (.app (.fix tunit tunit e) a, σ) :=
  srcR_det (appInR hA) (det_app (.appFix rfl ha) σ) (srcR_succ h (.pure (.appFix rfl ha')))

/-! ## The dispatcher (Stepper.lean's four, with the same induction) -/

/-- The tag test is in range when the dispatched value is: its result is a bool. -/
theorem tagInR {F v : Atom₂} {t : Nat} (hv : Atom.eval (.fst (Atom.subst v 0 F)) = some (.const (.int t)))
    (hI : Atom.InR₂ (Atom.subst v 0 F)) (k : Nat) :
    Atom.InR₂ (.prim .eq [.fst (Atom.subst v 0 F), .const (.int k)] : Atom₂) := by
  show (Atom.InR₂ (.fst (Atom.subst v 0 F)) ∧ True ∧ True) ∧
    ∀ w, Atom.eval (.prim .eq [.fst (Atom.subst v 0 F), .const (.int k)] : Atom₂) = some w → Atom.inR₂ w
  refine ⟨⟨hI, trivial, trivial⟩, fun w hw => ?_⟩
  rw [tag_eval hv k] at hw
  cases hw
  trivial

theorem dispatchR {F v : Atom₂} {t : Nat} {σ : Store}
    (hv : Atom.eval (.fst (Atom.subst v 0 F)) = some (.const (.int t))) (hI : Atom.InR₂ (Atom.subst v 0 F)) :
    ∀ (bs : List Code) (k j : Nat) (d b : Code), bs[j]? = some b → t = k + j →
      SrcInRange (((raiseT b).subst 0 v).subst 0 F, σ) →
      SrcInRange (((raiseT (chain k bs d)).subst 0 v).subst 0 F, σ) := by
  intro bs
  induction bs with
  | nil => intro k j d b hb; simp at hb
  | cons b₀ bs ih =>
    intro k j d b hb ht h
    show SrcInRange (.ite (.prim .eq [.fst (Atom.subst v 0 F), .const (.int k)])
      (((raiseT b₀).subst 0 v).subst 0 F) (((raiseT (chain (k + 1) bs d)).subst 0 v).subst 0 F), σ)
    cases j with
    | zero =>
      simp at hb
      subst hb
      exact srcR_ite_true (tag_eval hv k) (by simp [S₂, Const.toBool]; omega) (tagInR hv hI k) h
    | succ j =>
      simp at hb
      exact srcR_ite_false (tag_eval hv k) (by simp [S₂, Const.toBool]; omega) (tagInR hv hI k)
        (ih (k + 1) j d b hb (by omega) h)

theorem dispatch_defaultR {F v : Atom₂} {t : Nat} {σ : Store}
    (hv : Atom.eval (.fst (Atom.subst v 0 F)) = some (.const (.int t))) (hI : Atom.InR₂ (Atom.subst v 0 F)) :
    ∀ (bs : List Code) (k : Nat) (d : Code), t = k + bs.length →
      SrcInRange (((raiseT d).subst 0 v).subst 0 F, σ) →
      SrcInRange (((raiseT (chain k bs d)).subst 0 v).subst 0 F, σ) := by
  intro bs
  induction bs with
  | nil => intro k d _ h; exact h
  | cons b₀ bs ih =>
    intro k d ht h
    simp only [List.length_cons] at ht
    show SrcInRange (.ite (.prim .eq [.fst (Atom.subst v 0 F), .const (.int k)])
      (((raiseT b₀).subst 0 v).subst 0 F) (((raiseT (chain (k + 1) bs d)).subst 0 v).subst 0 F), σ)
    exact srcR_ite_false (tag_eval hv k) (by simp [S₂, Const.toBool]; omega) (tagInR hv hI k) (ih (k + 1) d (by omega) h)

/-- ENTER block t: one application of the dispatcher's fix atom, then `dispatchR`. -/
theorem enterR {D d : Code} {bs : List Code} {a v : Atom₂} {b : Code} {σ : Store} (t : Nat)
    (hD : D = chain 0 bs d) (ha : Atom.eval a = some v)
    (hv : Atom.eval (.fst (Atom.subst v 0 (.fix tunit tunit (raiseT D)))) = some (.const (.int t)))
    (hb : bs[t]? = some b) (hI : Atom.InR₂ (Atom.subst v 0 (.fix tunit tunit (raiseT D))))
    (hA : Atom.InR₂ a)
    (h : SrcInRange (((raiseT b).subst 0 v).subst 0 (.fix tunit tunit (raiseT D)), σ)) :
    SrcInRange (.app (.fix tunit tunit (raiseT D)) a, σ) := by
  have h' := dispatchR (σ := σ) hv hI bs 0 t d b hb (by omega) h
  rw [← hD] at h'
  exact srcR_det (appInR hA) (det_app (.appFix rfl ha) σ) h'

/-- ENTER the default: the tag is the block list's length. -/
theorem enter_defaultR {D d : Code} {bs : List Code} {a v : Atom₂} {σ : Store} (t : Nat)
    (hD : D = chain 0 bs d) (ha : Atom.eval a = some v)
    (hv : Atom.eval (.fst (Atom.subst v 0 (.fix tunit tunit (raiseT D)))) = some (.const (.int t)))
    (ht : t = bs.length) (hI : Atom.InR₂ (Atom.subst v 0 (.fix tunit tunit (raiseT D))))
    (hA : Atom.InR₂ a)
    (h : SrcInRange (((raiseT d).subst 0 v).subst 0 (.fix tunit tunit (raiseT D)), σ)) :
    SrcInRange (.app (.fix tunit tunit (raiseT D)) a, σ) := by
  have h' := dispatch_defaultR (σ := σ) hv hI bs 0 d (by omega) h
  rw [← hD] at h'
  exact srcR_det (appInR hA) (det_app (.appFix rfl ha) σ) h'

/-! ## The side goal: a head is in range -/

theorem inRange_of {x : Int} (h1 : -9223372036854775808 ≤ x) (h2 : x < 9223372036854775808) : inRange x = true := by
  simp only [inRange, decide_eq_true_eq]; exact ⟨h1, h2⟩

/-- Every 64-bit `toInt` is in range (the table index `0 + toIntS (x & 255)` is one). -/
theorem inR_toIntW (x : BitVec Width.w64.n) : inRange x.toInt = true := by
  have h1 : x.toInt < 2 ^ (Width.w64.n - 1) := BitVec.toInt_lt
  have h2 : -2 ^ (Width.w64.n - 1) ≤ x.toInt := BitVec.le_toInt x
  have hn : Width.w64.n - 1 = 63 := rfl
  rw [hn] at h1 h2
  exact inRange_of (by omega) (by omega)

/-- An atom with no `.prim` node evaluates no prim. It is checked structurally and never looks inside a constant's payload. -/
def Atom.noPrim : Atom₂ → Bool
  | .prim _ _ => false
  | .pair a b => Atom.noPrim a && Atom.noPrim b
  | .fst a => Atom.noPrim a
  | .snd a => Atom.noPrim a
  | .inl _ a => Atom.noPrim a
  | .inr _ a => Atom.noPrim a
  | _ => true

def noPrimL : List Atom₂ → Bool
  | [] => true
  | a :: as => Atom.noPrim a && noPrimL as

theorem inR_of_noPrim : ∀ {a : Atom₂}, Atom.noPrim a = true → Atom.InR₂ a
  | .var _, _ => trivial
  | .const _, _ => trivial
  | .prim _ _, h => by simp [Atom.noPrim] at h
  | .lam _ _, _ => trivial
  | .fix _ _ _, _ => trivial
  | .pair a b, h => by
      simp only [Atom.noPrim, Bool.and_eq_true] at h
      exact (And.intro (inR_of_noPrim (a := a) h.1) (inR_of_noPrim (a := b) h.2) : Atom.InR₂ a ∧ Atom.InR₂ b)
  | .fst a, h => (inR_of_noPrim (a := a) h : Atom.InR₂ a)
  | .snd a, h => (inR_of_noPrim (a := a) h : Atom.InR₂ a)
  | .inl _ a, h => (inR_of_noPrim (a := a) h : Atom.InR₂ a)
  | .inr _ a, h => (inR_of_noPrim (a := a) h : Atom.InR₂ a)

theorem inRL_of_noPrim : ∀ {as : List Atom₂}, noPrimL as = true → Atom.InRL₂ as
  | [], _ => trivial
  | a :: as, h => by
      simp only [noPrimL, Bool.and_eq_true] at h
      exact (And.intro (inR_of_noPrim h.1) (inRL_of_noPrim (as := as) h.2) : Atom.InR₂ a ∧ Atom.InRL₂ as)

/-- `hinr`: a head is in range. A prim-free head closes by `rfl` on `noPrim` (bf-220: the stepper's per-step simp over the
    growing crc payload exhausted block 4's 200,000 heartbeats), and only a head carrying a prim goes to simp. Unfold the predicate and the atom evaluator; an int result is in range by `omega` from the
    context's bounds (`inRange_of`'s side conditions) or because it is a 64-bit `toInt`. Fails unless the goal closes. The list
    adds a program's own unfoldings (its state constructor); `[Atom.InR₂]` adds nothing.
    TWO PHASES (bf-219's profile): a `simp only` over the predicate's structure first turns every `.const` into `True` WITHOUT
    rewriting its payload. A full simp over a state carrying DO8's eight-round crc payload ran past simp's step limit. Only the
    prim atoms left (small int adds) reach the full simp. -/
theorem inR_pair {a b : Atom₂} (ha : Atom.InR₂ a) (hb : Atom.InR₂ b) : Atom.InR₂ (.pair a b) :=
  (And.intro ha hb : Atom.InR₂ a ∧ Atom.InR₂ b)
theorem inR_fst {a : Atom₂} (h : Atom.InR₂ a) : Atom.InR₂ (.fst a) := h
/-- One link of an offset chain `a + 1`: in range when `a` is, `a` evaluates to x, and x + 1 is. CORRECTED (128th head, bf-237/238): as a
    `with_reducible refine inR_add1 ?_ ?_ ?_` alternative it NEVER fired — x occurs in no conclusion, so refine refuses it
    unassigned — and every chain link went to the simp fallback (the quadratic cost bf-235 measured). It is kept as inR_addN's step;
    the stepper takes chains by inR_chainE1 … inR_chainE8 below. -/
theorem inR_add1 {a : Atom₂} {x : Int} (ha : Atom.InR₂ a) (hx : Atom.eval a = some (.const (.int x)))
    (hr : inRange (x + 1) = true) : Atom.InR₂ (.prim .add [a, .const (.int 1)] : Atom₂) := by
  show (Atom.InR₂ a ∧ True ∧ True) ∧
    ∀ v, Atom.eval (.prim .add [a, .const (.int 1)] : Atom₂) = some v → Atom.inR₂ v
  have he : Atom.eval (.prim .add [a, .const (.int 1)] : Atom₂) = some (.const (.int (x + 1))) := by
    simp [Atom.eval, Atom.evalL, hx, VIRL1.constsOf, S₂, pInterp, Const.toL1, L1.Prim.interp, Const.ofL1]
  refine ⟨⟨ha, trivial, trivial⟩, fun v hv => ?_⟩
  rw [he] at hv; cases hv; exact hr
theorem inR_snd {a : Atom₂} (h : Atom.InR₂ a) : Atom.InR₂ (.snd a) := h
theorem inRL_cons {a : Atom₂} {as : List Atom₂} (h : Atom.InR₂ a) (hs : Atom.InRL₂ as) : Atom.InRL₂ (a :: as) :=
  (And.intro h hs : Atom.InR₂ a ∧ Atom.InRL₂ as)

/-! ## (1) An offset chain as one lemma -/

theorem eval_add1 {a : Atom₂} {x : Int} (hx : Atom.eval a = some (.const (.int x))) :
    Atom.eval (.prim .add [a, .const (.int 1)] : Atom₂) = some (.const (.int (x + 1))) := by
  simp [Atom.eval, Atom.evalL, hx, VIRL1.constsOf, S₂, pInterp, Const.toL1, L1.Prim.interp, Const.ofL1]

/-- `a` with `+ 1` applied k times. -/
def addN (a : Atom₂) : Nat → Atom₂
  | 0 => a
  | k + 1 => .prim .add [addN a k, .const (.int 1)]

theorem eval_addN {a : Atom₂} {x : Int} (hx : Atom.eval a = some (.const (.int x))) :
    ∀ k : Nat, Atom.eval (addN a k) = some (.const (.int (x + k)))
  | 0 => by simpa [addN] using hx
  | k + 1 => by
      show Atom.eval (.prim .add [addN a k, .const (.int 1)] : Atom₂) = _
      rw [eval_add1 (eval_addN hx k)]
      have hc : x + (k : Int) + 1 = x + ((k + 1 : Nat) : Int) := by omega
      rw [hc]

theorem inR_addN (k : Nat) {a : Atom₂} {x : Int} (ha : Atom.InR₂ a) (hx : Atom.eval a = some (.const (.int x)))
    (h0 : inRange x = true) (hk : inRange (x + k) = true) : Atom.InR₂ (addN a k) := by
  simp only [inRange, decide_eq_true_eq] at h0 hk
  induction k with
  | zero => exact ha
  | succ j ih =>
    exact inR_add1 (ih ⟨by omega, by omega⟩) (eval_addN hx j) (inRange_of (by omega) (by omega))

theorem inR_chainE1 {a : Atom₂} (ha : Atom.InR₂ a)
    (h : ∃ x : Int, Atom.eval a = some (.const (.int x)) ∧ inRange x = true ∧ inRange (x + 1) = true) :
    Atom.InR₂ ((.prim .add [a, .const (.int 1)]) : Atom₂) := by
  obtain ⟨x, hx, h0, hk⟩ := h
  exact inR_addN 1 ha hx h0 hk

theorem inR_chainE2 {a : Atom₂} (ha : Atom.InR₂ a)
    (h : ∃ x : Int, Atom.eval a = some (.const (.int x)) ∧ inRange x = true ∧ inRange (x + 2) = true) :
    Atom.InR₂ ((.prim .add [(.prim .add [a, .const (.int 1)]), .const (.int 1)]) : Atom₂) := by
  obtain ⟨x, hx, h0, hk⟩ := h
  exact inR_addN 2 ha hx h0 hk

theorem inR_chainE3 {a : Atom₂} (ha : Atom.InR₂ a)
    (h : ∃ x : Int, Atom.eval a = some (.const (.int x)) ∧ inRange x = true ∧ inRange (x + 3) = true) :
    Atom.InR₂ ((.prim .add [(.prim .add [(.prim .add [a, .const (.int 1)]), .const (.int 1)]), .const (.int 1)]) : Atom₂) := by
  obtain ⟨x, hx, h0, hk⟩ := h
  exact inR_addN 3 ha hx h0 hk

theorem inR_chainE4 {a : Atom₂} (ha : Atom.InR₂ a)
    (h : ∃ x : Int, Atom.eval a = some (.const (.int x)) ∧ inRange x = true ∧ inRange (x + 4) = true) :
    Atom.InR₂ ((.prim .add [(.prim .add [(.prim .add [(.prim .add [a, .const (.int 1)]), .const (.int 1)]), .const (.int 1)]), .const (.int 1)]) : Atom₂) := by
  obtain ⟨x, hx, h0, hk⟩ := h
  exact inR_addN 4 ha hx h0 hk

theorem inR_chainE5 {a : Atom₂} (ha : Atom.InR₂ a)
    (h : ∃ x : Int, Atom.eval a = some (.const (.int x)) ∧ inRange x = true ∧ inRange (x + 5) = true) :
    Atom.InR₂ ((.prim .add [(.prim .add [(.prim .add [(.prim .add [(.prim .add [a, .const (.int 1)]), .const (.int 1)]), .const (.int 1)]), .const (.int 1)]), .const (.int 1)]) : Atom₂) := by
  obtain ⟨x, hx, h0, hk⟩ := h
  exact inR_addN 5 ha hx h0 hk

theorem inR_chainE6 {a : Atom₂} (ha : Atom.InR₂ a)
    (h : ∃ x : Int, Atom.eval a = some (.const (.int x)) ∧ inRange x = true ∧ inRange (x + 6) = true) :
    Atom.InR₂ ((.prim .add [(.prim .add [(.prim .add [(.prim .add [(.prim .add [(.prim .add [a, .const (.int 1)]), .const (.int 1)]), .const (.int 1)]), .const (.int 1)]), .const (.int 1)]), .const (.int 1)]) : Atom₂) := by
  obtain ⟨x, hx, h0, hk⟩ := h
  exact inR_addN 6 ha hx h0 hk

theorem inR_chainE7 {a : Atom₂} (ha : Atom.InR₂ a)
    (h : ∃ x : Int, Atom.eval a = some (.const (.int x)) ∧ inRange x = true ∧ inRange (x + 7) = true) :
    Atom.InR₂ ((.prim .add [(.prim .add [(.prim .add [(.prim .add [(.prim .add [(.prim .add [(.prim .add [a, .const (.int 1)]), .const (.int 1)]), .const (.int 1)]), .const (.int 1)]), .const (.int 1)]), .const (.int 1)]), .const (.int 1)]) : Atom₂) := by
  obtain ⟨x, hx, h0, hk⟩ := h
  exact inR_addN 7 ha hx h0 hk

theorem inR_chainE8 {a : Atom₂} (ha : Atom.InR₂ a)
    (h : ∃ x : Int, Atom.eval a = some (.const (.int x)) ∧ inRange x = true ∧ inRange (x + 8) = true) :
    Atom.InR₂ ((.prim .add [(.prim .add [(.prim .add [(.prim .add [(.prim .add [(.prim .add [(.prim .add [(.prim .add [a, .const (.int 1)]), .const (.int 1)]), .const (.int 1)]), .const (.int 1)]), .const (.int 1)]), .const (.int 1)]), .const (.int 1)]), .const (.int 1)]) : Atom₂) := by
  obtain ⟨x, hx, h0, hk⟩ := h
  exact inR_addN 8 ha hx h0 hk


/-! ## (2) The table index -/

theorem inR_zadd_toInt (x : BitVec Width.w64.n) :
    Atom.InR₂ (.prim .add [.const (.int 0), .const (.int x.toInt)] : Atom₂) := by
  have he : Atom.eval (.prim .add [.const (.int 0), .const (.int x.toInt)] : Atom₂) = some (.const (.int (0 + x.toInt))) := by
    simp [Atom.eval, Atom.evalL, VIRL1.constsOf, S₂, pInterp, Const.toL1, L1.Prim.interp, Const.ofL1]
  show (True ∧ True ∧ True) ∧
    ∀ v, Atom.eval (.prim .add [.const (.int 0), .const (.int x.toInt)] : Atom₂) = some v → Atom.inR₂ v
  refine ⟨⟨trivial, trivial, trivial⟩, fun v hv => ?_⟩
  rw [he] at hv; cases hv
  show inRange (0 + x.toInt) = true
  rw [zero_add]; exact inR_toIntW x

/-! ## The side-goal tactic and the stepper (measured: bf-235 … bf-240) -/

/-- `hinr`: a head is in range. Prim-free pieces close by `noPrim` decided; pairs, projections and list cells split by
    lemmas under `with_reducible`; an offset chain of depth 1–8 is ONE `inR_chainE` (its base's value in one ∃, closed by
    `⟨_, rfl, …⟩` so rfl assigns it before omega runs); the table index `0 + toInt` is `inR_zadd_toInt`; only what is left
    reaches the two-phase simp. bf-239: block 4's eight buf loads 645,637 → 43,681 heartbeats. -/
macro "hinr" "[" hs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| first
  | with_reducible exact inRL_of_noPrim (by decide)
  | with_reducible exact inR_of_noPrim (by decide)
  | (repeat' (first | with_reducible exact inR_of_noPrim (by decide) | with_reducible exact inRL_of_noPrim (by decide) | with_reducible refine inR_pair ?_ ?_ | with_reducible refine inR_fst ?_ | with_reducible refine inR_snd ?_ | with_reducible refine inRL_cons ?_ ?_ | with_reducible refine inR_chainE8 ?_ ?_ | with_reducible refine inR_chainE7 ?_ ?_ | with_reducible refine inR_chainE6 ?_ ?_ | with_reducible refine inR_chainE5 ?_ ?_ | with_reducible refine inR_chainE4 ?_ ?_ | with_reducible refine inR_chainE3 ?_ ?_ | with_reducible refine inR_chainE2 ?_ ?_ | with_reducible refine inR_chainE1 ?_ ?_ | ((with_reducible show Exists _); exact ⟨_, rfl, inRange_of (by omega) (by omega), inRange_of (by omega) (by omega)⟩) | with_reducible exact inR_zadd_toInt _ | exact inRange_of (by omega) (by omega) | rfl)
     all_goals ((simp only [Tm.HeadInR, Atom.InR₂, Atom.InRL₂,
  Atom.subst, Atom.substL, true_and, and_true, and_self, $hs,*]) <;> (simp (disch := omega) [Tm.HeadInR, Atom.InR₂,
  Atom.InRL₂, Atom.inR₂, Atom.eval, Atom.evalL, VIRL1.constsOf, S₂, pInterp, Const.toL1, L1.Prim.interp, Const.ofL1, Atom.subst,
  Atom.substL, inRange_of, inR_toIntW, $hs,*]))))

/-- The in-block stepper: vstepC's alternatives as R-STEP rules. A prim-free head is checked by the term
    `inRL_of_noPrim rfl` before any tactic; otherwise `hinr`. Layer ops carry their EXACT value (bf-235: srcR_mopB's
    erasure cost more than it saved, 751,346 vs 1,020,739 for block 4); srcR_mopB is kept for a cut that needs a word
    to be ANY word (SrcCv's s4). -/
macro "vstepR" : tactic => `(tactic| first
  | refine srcR_letRet rfl (inR_of_noPrim rfl) ?_
  | refine srcR_letRet rfl (by hinr [Atom.InR₂]) ?_
  | refine srcR_mop rfl rfl (inRL_of_noPrim rfl) ?_
  | refine srcR_mop rfl rfl (by hinr [Atom.InR₂]) ?_
  | (refine srcR_ite_true rfl ?_ (by hinr [Atom.InR₂]) ?_; (simp [S₂, Const.toBool, Const.ofL1, Cmp.ap, Width.n, BitVec.ult, BitVec.ule] <;> vomega))
  | (refine srcR_ite_false rfl ?_ (by hinr [Atom.InR₂]) ?_; (simp [S₂, Const.toBool, Const.ofL1, Cmp.ap, Width.n, BitVec.ult, BitVec.ule] <;> vomega))
  | refine srcR_ld rfl (inRL_of_noPrim rfl) (fun _ => ?_)
  | refine srcR_ld rfl (by hinr [Atom.InR₂]) (fun _ => ?_)
  | fail "vstepR: no in-block rule applies")

syntax "vrunR " ident : tactic
macro_rules
  | `(tactic| vrunR $h) => `(tactic| ((try vnorm $h); repeat (any_goals (vstepR; try vnorm $h))))

/-! ## Controls: `hinr` closes the two shapes crc32 needs, and the predicate is not vacuous -/

/-- An offset chain under its bound (crc32's DO8 shape, depth 2). -/
example (o b : Int) (e : Tm₂) (h0 : 0 ≤ o) (h1 : o + 8 ≤ 2 ^ 60) :
    Tm.HeadInR (.letOp .load [.const (.cap b), .prim .add [.prim .add [.const (.int o), .const (.int 1)], .const (.int 1)]]
      tunit e) := by hinr [Atom.InR₂]

/-- An offset chain of DEPTH 8 under its bound (block 4's jump shape; bf-230 timed out on it inside s4). -/
example (o : Int) (h0 : 0 ≤ o) (h1 : o + 8 ≤ 2 ^ 60) :
    Atom.InR₂ (.prim .add [.prim .add [.prim .add [.prim .add [.prim .add [.prim .add [.prim .add [.prim .add [.const (.int o),
      .const (.int 1)], .const (.int 1)], .const (.int 1)], .const (.int 1)], .const (.int 1)], .const (.int 1)], .const (.int 1)],
      .const (.int 1)] : Atom₂) := by hinr [Atom.InR₂]

/-- ON THE AXIS (bf-239 I0): the depth-8 chain by `inR_chainE8` and its ∃ closer, with NO simp fallback, so a mismatch or an
    unassigned value is an error here, never a silent simp proof (the control above passes either way). -/
example (o : Int) (h0 : 0 ≤ o) (h1 : o + 8 ≤ 2 ^ 60) :
    Atom.InR₂ (.prim .add [.prim .add [.prim .add [.prim .add [.prim .add [.prim .add [.prim .add [.prim .add [.const (.int o),
      .const (.int 1)], .const (.int 1)], .const (.int 1)], .const (.int 1)], .const (.int 1)], .const (.int 1)], .const (.int 1)],
      .const (.int 1)] : Atom₂) := by
  with_reducible refine inR_chainE8 ?_ ?_
  · exact inR_of_noPrim rfl
  · exact ⟨_, rfl, inRange_of (by omega) (by omega), inRange_of (by omega) (by omega)⟩

/-- A table index (`0 + toInt`). -/
example (g : Int) (x : BitVec Width.w64.n) (e : Tm₂) :
    Tm.HeadInR (.letOp .load [.const (.cap g), .prim .add [.const (.int 0), .const (.int x.toInt)]] tunit e) := by hinr [Atom.InR₂]

/-- NEGATIVE: an add past 2⁶³ − 1 is NOT in range, so `Tm.HeadInR` is not vacuous on the shape `hinr` closes above. -/
theorem ctl_not_inR : ¬ Tm.HeadInR (.ret (.prim .add [.const (.int (2 ^ 63 - 1)), .const (.int 1)]) : Tm₂) := by
  simp [Tm.HeadInR, Atom.InR₂, Atom.InRL₂, Atom.inR₂, Atom.eval, Atom.evalL, VIRL1.constsOf, S₂, pInterp, Const.toL1,
    L1.Prim.interp, Const.ofL1, inRange]

end Brownfield.SR

#print axioms Brownfield.SR.srcR_det
#print axioms Brownfield.SR.srcR_ret
#print axioms Brownfield.SR.srcR_mop
#print axioms Brownfield.SR.srcR_ld
#print axioms Brownfield.SR.jumpR
#print axioms Brownfield.SR.dispatchR
#print axioms Brownfield.SR.dispatch_defaultR
#print axioms Brownfield.SR.enterR
#print axioms Brownfield.SR.enter_defaultR
#print axioms Brownfield.SR.inR_toIntW
#print axioms Brownfield.SR.ctl_not_inR
#print axioms Brownfield.SR.inR_addN
#print axioms Brownfield.SR.inR_chainE8
#print axioms Brownfield.SR.inR_zadd_toInt
