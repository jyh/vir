/-
  STATUS-vir row 1010 (PRICE-STEPS-DN.md, arms A and B): StepsCheckL's checker with LET-BLOCKS and D-STORE.
  D-STORE (arm B): a store refines the box as a load does (`ldRef`, under the same flag `dload`): `stepW` faults a store
  outside [0, len) as it faults a load.
  GENERIC: names no program. StepsCheckL.lean is used as it is (its words, boxes, abstract values and their lemmas); nothing is edited.
  A let-block is `letE c₁ c₂` whose first part c₁ is more than a return: it branches, loads, and returns, and c₂ runs on the words it
  returns put before the env of the letE (`stepW`: letE pushes (c₂, ρ), a ret with a frame pops it). StepsCheckL refuses it.
  `chkK` is `chkL` but for that case: it checks c₁ with `chkLet`, whose `ret` hands its words to a continuation, here
  `fun ws B s => chkK … c₂ (ws ++ ρ) B s`. So both stay structural (the kernel evaluates them; a well-founded one would not reduce).
  In a let-block's first part: a call is refused (it would carry the frame); a load at a NEGATIVE CONSTANT index is a FAULT leaf, only
  its price is checked (`stepW` needs 0 ≤ index, so the run ends there); a nested let-block is refused; anything else as `chkL`.
  `chkLet_sound`, `chkK_sound`, `cheap_labelK`, `cheap_mainK`: as StepsCheckL's, the runs now from `.run c ρ [(c₂, ρ₂)]` inside one.
-/
import Brownfield.StepsCheckL

namespace Brownfield.NSK
open VIRC S3 K7 Brownfield.NS Brownfield.NS2 Brownfield.NSL

/-- A negative constant: a load at it faults. -/
def negIdx : AVL → Bool
  | .con c => decide (c.toInt < 0)
  | _ => false

theorem negIdx_sound {p : LP} {v : AVL} {w : W} (h : negIdx v = true) (hv : v.Holds p w) : w.toInt < 0 := by
  cases v <;> simp only [negIdx, Bool.false_eq_true, decide_eq_true_eq] at h
  simp only [AVL.Holds] at hv
  rw [hv]; exact h

/-- A let-block's first part, its `ret` handing (the words, the box, the price) to `kont`. -/
def chkLet (P : ParL) (a rx rd : Nat) (zi : Bool) (kont : List AVL → Box → Nat → Bool) (c : WCode) (ρ : List AVL) (B : Box)
    (s : Nat) : Bool :=
  match c with
  | .ret o => B.empty || (decide (s + cost P.nt (.ret o) ≤ low a rx rd B) && kont (evalAL ρ o) B (s + cost P.nt (.ret o)))
  | .letE c₁ c₂ => B.empty ||
    match c₁ with
    | .ret o => decide (s + (7 + cost P.nt (.ret o)) ≤ low a rx rd B) &&
        chkLet P a rx rd zi kont c₂ (evalAL ρ o ++ ρ) B (s + (7 + cost P.nt (.ret o)))
    | _ => false
  | .load off i c => B.empty ||
    (decide (s + cost P.nt (.load off i c) ≤ low a rx rd B) &&
      (negIdx (avL (evalAL ρ i) 0) ||
        chkLet P a rx rd zi kont c (.top :: ρ) (ldRef P.dload zi (avL ρ (off + 1)) (avL (evalAL ρ i) 0) B)
          (s + cost P.nt (.load off i c))))
  | .store off i v c => B.empty ||
    (decide (s + cost P.nt (.store off i v c) ≤ low a rx rd B) &&
      chkLet P a rx rd zi kont c (.top :: .top :: ρ) (ldRef P.dload zi (avL ρ (off + 1)) (avL (evalAL ρ i) 0) B)
        (s + cost P.nt (.store off i v c)))
  | .app _ _ => B.empty
  | .ite o c₁ c₂ => B.empty ||
    (decide (s + cost P.nt (.ite o c₁ c₂) ≤ low a rx rd B) &&
      chkLet P a rx rd zi kont c₁ ρ (refineL true (avL (evalAL ρ o) 0) B) (s + cost P.nt (.ite o c₁ c₂)) &&
      chkLet P a rx rd zi kont c₂ ρ (refineL false (avL (evalAL ρ o) 0) B) (s + cost P.nt (.ite o c₁ c₂)))
  | .case _ _ _ _ _ => false
  | .mop q os c => B.empty ||
    (decide (s + cost P.nt (.mop q os c) ≤ low a rx rd B) &&
      chkLet P a rx rd zi kont c (mopL P.xoff q (evalAL ρ (catOf os)) :: ρ) B (s + cost P.nt (.mop q os c)))
termination_by structural c

/-- `chkL`, with let-blocks. -/
def chkK (P : ParL) (a rx rd : Nat) (zi : Bool) (c : WCode) (ρ : List AVL) (B : Box) (s : Nat) : Bool :=
  match c with
  | .ret o => B.empty || decide (s + cost P.nt (.ret o) ≤ low a rx rd B)
  | .letE c₁ c₂ => B.empty ||
    match c₁ with
    | .ret o => decide (s + (7 + cost P.nt (.ret o)) ≤ low a rx rd B) &&
        chkK P a rx rd zi c₂ (evalAL ρ o ++ ρ) B (s + (7 + cost P.nt (.ret o)))
    | _ => decide (s + 7 ≤ low a rx rd B) &&
        chkLet P a rx rd zi (fun ws B' s' => chkK P a rx rd zi c₂ (ws ++ ρ) B' s') c₁ ρ B (s + 7)
  | .load off i c => B.empty ||
    (decide (s + cost P.nt (.load off i c) ≤ low a rx rd B) &&
      chkK P a rx rd zi c (.top :: ρ) (ldRef P.dload zi (avL ρ (off + 1)) (avL (evalAL ρ i) 0) B) (s + cost P.nt (.load off i c)))
  | .store off i v c => B.empty ||
    (decide (s + cost P.nt (.store off i v c) ≤ low a rx rd B) &&
      chkK P a rx rd zi c (.top :: .top :: ρ) (ldRef P.dload zi (avL ρ (off + 1)) (avL (evalAL ρ i) 0) B)
        (s + cost P.nt (.store off i v c)))
  | .app f x => B.empty ||
    (decide (s + cost P.nt (.app f x) ≤ low a rx rd B) &&
      (match avL (evalAL ρ f) 0 with
        | .con l => decide (l.toNat = P.idx)
        | _ => false) && callOkL P a rx rd zi (evalAL ρ x) B (s + cost P.nt (.app f x)))
  | .ite o c₁ c₂ => B.empty ||
    (decide (s + cost P.nt (.ite o c₁ c₂) ≤ low a rx rd B) &&
      chkK P a rx rd zi c₁ ρ (refineL true (avL (evalAL ρ o) 0) B) (s + cost P.nt (.ite o c₁ c₂)) &&
      chkK P a rx rd zi c₂ ρ (refineL false (avL (evalAL ρ o) 0) B) (s + cost P.nt (.ite o c₁ c₂)))
  | .case _ _ _ _ _ => false
  | .mop q os c => B.empty ||
    (decide (s + cost P.nt (.mop q os c) ≤ low a rx rd B) &&
      chkK P a rx rd zi c (mopL P.xoff q (evalAL ρ (catOf os)) :: ρ) B (s + cost P.nt (.mop q os c)))
termination_by structural c

/-- The checker accepts every label from k on. -/
def labelsK (P : ParL) (body : WCode) : List EntL → Nat → Bool
  | [], _ => true
  | e :: es, k => chkK P e.a e.rx e.rd e.zi body (entryL P k e) e.B 0 && labelsK P body es (k + 1)

/-- The labels from k on that the checker does not accept: the controls name them. -/
def refusedK (P : ParL) (body : WCode) : List EntL → Nat → List Nat
  | [], _ => []
  | e :: es, k => (if chkK P e.a e.rx e.rd e.zi body (entryL P k e) e.B 0 then [] else [k]) ++ refusedK P body es (k + 1)

/-! ## It is right -/

theorem chkLet_cost {P : ParL} {a rx rd : Nat} {zi : Bool} {kont : List AVL → Box → Nat → Bool} {c : WCode} {ρA : List AVL}
    {B : Box} {s : Nat} {p : LP} (h : chkLet P a rx rd zi kont c ρA B s = true) (hB : InL B p) :
    s + cost P.nt c ≤ a + rx * p.x.toNat + rd * p.d := by
  have hx := low_leL (a := a) (rx := rx) (rd := rd) hB
  have hn := InL.not_empty hB
  cases c with
  | case _ _ _ _ _ => simp [chkLet] at h
  | app _ _ => simp [chkLet, hn] at h
  | letE c₁ c₂ =>
    cases c₁ <;> simp only [chkLet, hn, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true] at h
    have h7 : cost P.nt (.letE (.ret ‹_›) c₂) = 7 := rfl
    omega
  | _ =>
    simp only [chkLet, hn, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at h
    omega

theorem chkK_cost {P : ParL} {a rx rd : Nat} {zi : Bool} {c : WCode} {ρA : List AVL} {B : Box} {s : Nat} {p : LP}
    (h : chkK P a rx rd zi c ρA B s = true) (hB : InL B p) : s + cost P.nt c ≤ a + rx * p.x.toNat + rd * p.d := by
  have hx := low_leL (a := a) (rx := rx) (rd := rd) hB
  have hn := InL.not_empty hB
  cases c with
  | case _ _ _ _ _ => simp [chkK] at h
  | letE c₁ c₂ =>
    have h7 : cost P.nt (.letE c₁ c₂) = 7 := rfl
    rw [h7]
    cases c₁ <;> simp only [chkK, hn, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at h <;> omega
  | _ =>
    simp only [chkK, hn, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at h
    omega

section
variable {tbl : Table}

/-- **chkLet_sound.** Inside a let-block whose continuation is right for runs of fewer than N steps, an accepted first part's
    runs of N steps cost what the claim allows. -/
theorem chkLet_sound {P : ParL} (hnt : tbl.length = P.nt) {a rx rd : Nat} {zi : Bool} {kont : List AVL → Box → Nat → Bool}
    {c₂ : WCode} {ρo : List W} {p : LP} :
    ∀ (N : Nat), (∀ n, n < N → ∀ (wsA : List AVL) (ws : List W) (B : Box) (s : Nat) (m : WMem) (W₁ : WSt × WMem),
        kont wsA B s = true → List.Forall₂ (AVL.Holds p) wsA ws → InL B p → WN tbl n (.run c₂ (ws ++ ρo) [], m) W₁ →
        ∃ t, s + t ≤ a + rx * p.x.toNat + rd * p.d ∧ WC tbl t (.run c₂ (ws ++ ρo) [], m) W₁) →
      ∀ {c : WCode} {ρA : List AVL} {ρ : List W} {B : Box} {s : Nat} {m : WMem} {W₁ : WSt × WMem},
      chkLet P a rx rd zi kont c ρA B s = true → List.Forall₂ (AVL.Holds p) ρA ρ → InL B p → (zi = true → p.i = 0) →
      WN tbl N (.run c ρ [(c₂, ρo)], m) W₁ → ∃ t, s + t ≤ a + rx * p.x.toNat + rd * p.d ∧ WC tbl t (.run c ρ [(c₂, ρo)], m) W₁ := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro hk c ρA ρ B s m W₁ hc hρ hB hz hr
  have hcost := chkLet_cost hc hB
  have hn := InL.not_empty hB
  have hlow := low_leL (a := a) (rx := rx) (rd := rd) hB
  cases hr with
  | refl => exact ⟨0, by omega, .refl _⟩
  | step hs hr =>
    rename_i n W'
    have hs0 := hs
    cases c with
    | ret o =>
      simp only [chkLet, hn, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hc
      simp only [stepW] at hs
      cases he : evalW ρ o with
      | ok ws =>
        simp only [he, Option.some.injEq] at hs; subst hs
        exact glue hnt hs0 (hk n (by omega) _ ws B _ m W₁ hc.2 (evalAL_sound hρ o he) hB hr)
      | ovf => simp only [he, Option.some.injEq] at hs; subst hs; exact glue hnt hs0 (ended rfl hr hcost)
      | bad => simp [he] at hs
    | letE c₁ c₃ =>
      cases c₁ <;> simp only [chkLet, hn, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true] at hc
      rename_i o
      simp only [stepW, Option.some.injEq] at hs; subst hs
      have h7 : cost P.nt (.letE (.ret o) c₃) = 7 := rfl
      refine glue hnt hs0 ?_
      cases hr with
      | refl => exact ⟨0, by omega, .refl _⟩
      | step hs hr =>
        rename_i n W'
        have hs1 := hs
        simp only [stepW] at hs
        cases he : evalW ρ o <;> simp only [he, Option.some.injEq, reduceCtorEq] at hs <;> subst hs
        · refine glue hnt hs1 ?_
          have := ih n (by omega) (fun n' hn' => hk n' (by omega)) hc.2 (List.rel_append (evalAL_sound hρ o he) hρ) hB hz hr
          rw [h7, Nat.add_assoc s 7]; exact this
        · exact glue hnt hs1 (ended rfl hr (by omega))
    | load off i c =>
      simp only [chkLet, hn, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at hc
      simp only [stepW] at hs
      split at hs
      · rename_i base len iw hb hl he
        split at hs
        · rename_i hin
          simp only [Option.some.injEq] at hs; subst hs
          rcases hc.2 with hneg | hc2
          · have hneg' := negIdx_sound hneg (holds_headL (evalAL_sound hρ i he))
            exact absurd hin.1 (by omega)
          · have hB' := ldRef_sound (dl := P.dload) (holds_avL hρ (off + 1) hl) (holds_headL (evalAL_sound hρ i he)) hz hin hB
            exact glue hnt hs0 (ih n (by omega) (fun n' hn' => hk n' (by omega)) hc2 (.cons trivial hρ) hB' hz hr)
        · simp only [Option.some.injEq] at hs; subst hs; exact glue hnt hs0 (ended rfl hr hcost)
      · simp only [Option.some.injEq] at hs; subst hs; exact glue hnt hs0 (ended rfl hr hcost)
      · cases hs
    | store off i v c =>
      simp only [chkLet, hn, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hc
      simp only [stepW] at hs
      split at hs
      · rename_i base len iw x hb hl he hv
        split at hs
        · rename_i hin
          simp only [Option.some.injEq] at hs; subst hs
          have hB' := ldRef_sound (dl := P.dload) (holds_avL hρ (off + 1) hl) (holds_headL (evalAL_sound hρ i he)) hz hin hB
          exact glue hnt hs0 (ih n (by omega) (fun n' hn' => hk n' (by omega)) hc.2 (.cons trivial (.cons trivial hρ)) hB' hz hr)
        · simp only [Option.some.injEq] at hs; subst hs; exact glue hnt hs0 (ended rfl hr hcost)
      · simp only [Option.some.injEq] at hs; subst hs; exact glue hnt hs0 (ended rfl hr hcost)
      · simp only [Option.some.injEq] at hs; subst hs; exact glue hnt hs0 (ended rfl hr hcost)
      · cases hs
    | mop q os c =>
      simp only [chkLet, hn, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hc
      simp only [stepW, evalWL_catOf] at hs
      cases he : evalW ρ (catOf os) with
      | bad => simp [he] at hs
      | ovf => simp only [he, Option.some.injEq] at hs; subst hs; exact glue hnt hs0 (ended rfl hr hcost)
      | ok xs =>
        simp only [he] at hs
        cases hd : decWL q.args xs with
        | none => simp [hd] at hs
        | some cs =>
          simp only [hd] at hs
          cases ha : q.apply cs with
          | none => simp only [ha, Option.some.injEq] at hs; subst hs; exact glue hnt hs0 (ended rfl hr hcost)
          | some r =>
            simp only [ha, Option.some.injEq] at hs; subst hs
            exact glue hnt hs0 (ih n (by omega) (fun n' hn' => hk n' (by omega)) hc.2
              (.cons (mopL_sound (evalAL_sound hρ _ he) hd ha) hρ) hB hz hr)
    | case _ _ _ _ _ => simp [chkLet] at hc
    | ite o c₁ c₃ =>
      simp only [chkLet, hn, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hc
      simp only [stepW] at hs
      split at hs
      · rename_i w he
        have hw := holds_headL (evalAL_sound hρ o he)
        split at hs
        · rename_i hw1; subst hw1
          simp only [Option.some.injEq] at hs; subst hs
          exact glue hnt hs0 (ih n (by omega) (fun n' hn' => hk n' (by omega)) hc.1.2 hρ (refineL_sound (t := true) hw hB) hz hr)
        · split at hs
          · rename_i hw0; subst hw0
            simp only [Option.some.injEq] at hs; subst hs
            exact glue hnt hs0 (ih n (by omega) (fun n' hn' => hk n' (by omega)) hc.2 hρ (refineL_sound (t := false) hw hB) hz hr)
          · cases hs
      · simp only [Option.some.injEq] at hs; subst hs; exact glue hnt hs0 (ended rfl hr hcost)
      · cases hs
    | app f y => simp [chkLet, hn] at hc

/-- **chkK_sound.** An accepted code's runs cost what the claim allows, if every label's code is accepted. -/
theorem chkK_sound {P : ParL} (hnt : tbl.length = P.nt) {body : WCode} (hbody : tbl[P.idx]? = some (true, body))
    (hT : ∀ (k : Nat) (e : EntL), P.T[k]? = some e → chkK P e.a e.rx e.rd e.zi body (entryL P k e) e.B 0 = true) :
    ∀ (N : Nat) {c : WCode} {ρA : List AVL} {ρ : List W} {p : LP} {B : Box} {s a rx rd : Nat} {zi : Bool} {m : WMem}
      {W₁ : WSt × WMem},
      chkK P a rx rd zi c ρA B s = true → List.Forall₂ (AVL.Holds p) ρA ρ → InL B p → (zi = true → p.i = 0) →
      WN tbl N (.run c ρ [], m) W₁ → ∃ t, s + t ≤ a + rx * p.x.toNat + rd * p.d ∧ WC tbl t (.run c ρ [], m) W₁ := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro c ρA ρ p B s a rx rd zi m W₁ hc hρ hB hz hr
  have hcost := chkK_cost hc hB
  have hn := InL.not_empty hB
  have hlow := low_leL (a := a) (rx := rx) (rd := rd) hB
  cases hr with
  | refl => exact ⟨0, by omega, .refl _⟩
  | step hs hr =>
    rename_i n W'
    have hs0 := hs
    cases c with
    | ret o =>
      simp only [stepW] at hs
      cases he : evalW ρ o <;> simp only [he, Option.some.injEq, reduceCtorEq] at hs <;> subst hs <;>
        exact glue hnt hs0 (ended rfl hr hcost)
    | letE c₁ c₂ =>
      have h7 : cost P.nt (.letE c₁ c₂) = 7 := rfl
      simp only [chkK, hn, Bool.false_or] at hc
      split at hc
      · rename_i o
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        simp only [stepW, Option.some.injEq] at hs; subst hs
        refine glue hnt hs0 ?_
        cases hr with
        | refl => exact ⟨0, by omega, .refl _⟩
        | step hs hr =>
          rename_i n W'
          have hs1 := hs
          simp only [stepW] at hs
          cases he : evalW ρ o <;> simp only [he, Option.some.injEq, reduceCtorEq] at hs <;> subst hs
          · refine glue hnt hs1 ?_
            have := ih n (by omega) hc.2 (List.rel_append (evalAL_sound hρ o he) hρ) hB hz hr
            rw [h7, Nat.add_assoc s 7]; exact this
          · exact glue hnt hs1 (ended rfl hr (by omega))
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        simp only [stepW, Option.some.injEq] at hs; subst hs
        refine glue hnt hs0 ?_
        rw [h7]
        exact chkLet_sound (c₂ := c₂) (ρo := ρ) hnt n
          (fun n' hn' wsA ws B' s' m' W' hkt hws hB' hr' => ih n' (by omega) hkt (List.rel_append hws hρ) hB' hz hr')
          hc.2 hρ hB hz hr
    | load off i c =>
      simp only [chkK, hn, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hc
      simp only [stepW] at hs
      split at hs
      · rename_i base len iw hb hl he
        split at hs
        · rename_i hin
          simp only [Option.some.injEq] at hs; subst hs
          have hB' := ldRef_sound (dl := P.dload) (holds_avL hρ (off + 1) hl) (holds_headL (evalAL_sound hρ i he)) hz hin hB
          exact glue hnt hs0 (ih n (by omega) hc.2 (.cons trivial hρ) hB' hz hr)
        · simp only [Option.some.injEq] at hs; subst hs; exact glue hnt hs0 (ended rfl hr hcost)
      · simp only [Option.some.injEq] at hs; subst hs; exact glue hnt hs0 (ended rfl hr hcost)
      · cases hs
    | store off i v c =>
      simp only [chkK, hn, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hc
      simp only [stepW] at hs
      split at hs
      · rename_i base len iw x hb hl he hv
        split at hs
        · rename_i hin
          simp only [Option.some.injEq] at hs; subst hs
          have hB' := ldRef_sound (dl := P.dload) (holds_avL hρ (off + 1) hl) (holds_headL (evalAL_sound hρ i he)) hz hin hB
          exact glue hnt hs0 (ih n (by omega) hc.2 (.cons trivial (.cons trivial hρ)) hB' hz hr)
        · simp only [Option.some.injEq] at hs; subst hs; exact glue hnt hs0 (ended rfl hr hcost)
      · simp only [Option.some.injEq] at hs; subst hs; exact glue hnt hs0 (ended rfl hr hcost)
      · simp only [Option.some.injEq] at hs; subst hs; exact glue hnt hs0 (ended rfl hr hcost)
      · cases hs
    | mop q os c =>
      simp only [chkK, hn, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hc
      simp only [stepW, evalWL_catOf] at hs
      cases he : evalW ρ (catOf os) with
      | bad => simp [he] at hs
      | ovf => simp only [he, Option.some.injEq] at hs; subst hs; exact glue hnt hs0 (ended rfl hr hcost)
      | ok xs =>
        simp only [he] at hs
        cases hd : decWL q.args xs with
        | none => simp [hd] at hs
        | some cs =>
          simp only [hd] at hs
          cases ha : q.apply cs with
          | none => simp only [ha, Option.some.injEq] at hs; subst hs; exact glue hnt hs0 (ended rfl hr hcost)
          | some r =>
            simp only [ha, Option.some.injEq] at hs; subst hs
            exact glue hnt hs0 (ih n (by omega) hc.2 (.cons (mopL_sound (evalAL_sound hρ _ he) hd ha) hρ) hB hz hr)
    | case _ _ _ _ _ => simp [chkK] at hc
    | ite o c₁ c₂ =>
      simp only [chkK, hn, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hc
      simp only [stepW] at hs
      split at hs
      · rename_i w he
        have hw := holds_headL (evalAL_sound hρ o he)
        split at hs
        · rename_i hw1; subst hw1
          simp only [Option.some.injEq] at hs; subst hs
          exact glue hnt hs0 (ih n (by omega) hc.1.2 hρ (refineL_sound (t := true) hw hB) hz hr)
        · split at hs
          · rename_i hw0; subst hw0
            simp only [Option.some.injEq] at hs; subst hs
            exact glue hnt hs0 (ih n (by omega) hc.2 hρ (refineL_sound (t := false) hw hB) hz hr)
          · cases hs
      · simp only [Option.some.injEq] at hs; subst hs; exact glue hnt hs0 (ended rfl hr hcost)
      · cases hs
    | app f y =>
      simp only [chkK, hn, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨-, hl⟩, hcall⟩ := hc
      simp only [stepW] at hs
      split at hs
      · rename_i l ws hf hy
        have hlv := holds_headL (evalAL_sound hρ f hf)
        have hidx : l.toNat = P.idx := by
          split at hl
          · rename_i l' hl'
            rw [hl'] at hlv
            rw [show l = l' from hlv]; exact of_decide_eq_true hl
          · cases hl
        rw [hidx, hbody] at hs
        simp only [Option.some.injEq] at hs; subst hs
        refine glue hnt hs0 ?_
        have hws := evalAL_sound hρ y hy
        obtain ⟨k, e, g0, ge, gn, gz, gx, gd, c1, c2, c3, c4⟩ := callOkL_spec hcall
        obtain ⟨x', hx1, hx2, hx3, hx4⟩ := x_val (pos := e.px) gx hB (fun w hw => holds_avL hws e.px hw)
        obtain ⟨ne1, ne2⟩ := dOk_ne gd
        obtain ⟨d1, d2, d3, d4⟩ := d_val (x' := x') gd hB hz (holds_getD hws e.pi ne1) (holds_getD hws e.pl ne2)
        have hent : List.Forall₂ (AVL.Holds ⟨x', ws[e.pi]?.getD 0, ws[e.pl]?.getD 0⟩) (entryL P k.toNat e) (ws ++ [l]) :=
          entryL_holds (by rw [← hws.length_eq]; exact gn)
            (fun w hw => by have := holds_avL hws 0 hw; rw [g0] at this; exact this)
            hx1 (fun _ w hw => by simp only [hw, Option.getD_some]) (fun w hw => by simp only [hw, Option.getD_some]) hidx
        have hB2 : InL e.B ⟨x', ws[e.pi]?.getD 0, ws[e.pl]?.getD 0⟩ := ⟨hx2, hx3, d1, d2⟩
        obtain ⟨t, t1, t2⟩ := ih n (by omega) (hT _ e ge) hent hB2 (fun h => by rw [gz] at h; cases h) hr
        have hin := fits_insideL gx d4 c1 c2 c3 c4 hB.1 hB.2.1 hB.2.2.1 hB.2.2.2
        dsimp only at t1
        rw [hx4, d3] at t1
        exact ⟨t, by omega, t2⟩
      · simp only [Option.some.injEq] at hs; subst hs; exact glue hnt hs0 (ended rfl hr hcost)
      · simp only [Option.some.injEq] at hs; subst hs; exact glue hnt hs0 (ended rfl hr hcost)
      · cases hs

theorem labelsK_spec {P : ParL} {body : WCode} : ∀ {es : List EntL} {k : Nat}, labelsK P body es k = true →
    ∀ (i : Nat) (e : EntL), es[i]? = some e → chkK P e.a e.rx e.rd e.zi body (entryL P (k + i) e) e.B 0 = true
  | [], _, _, i, e, he => by simp at he
  | e₀ :: es, k, h, i, e, he => by
    simp only [labelsK, Bool.and_eq_true] at h
    cases i with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at he; subst he; exact h.1
    | succ i =>
      have := labelsK_spec h.2 i e (by simpa using he)
      rw [show k + (i + 1) = k + 1 + i by omega]; exact this

/-- **cheap_labelK.** If the checker accepts every label, then from label k, with (x, d) in its box, every run costs at most
    a + rx * x + rd * d. -/
theorem cheap_labelK {P : ParL} (hnt : tbl.length = P.nt) {body : WCode} (hbody : tbl[P.idx]? = some (true, body))
    (hT : labelsK P body P.T 0 = true) {k : Nat} {e : EntL} (he : P.T[k]? = some e) {p : LP} {ρ : List W}
    (hρ : List.Forall₂ (AVL.Holds p) (entryL P k e) ρ) (hB : InL e.B p) (hz : e.zi = true → p.i = 0) (m : WMem) :
    Cheap tbl (e.a + e.rx * p.x.toNat + e.rd * p.d) (.run body ρ [], m) := by
  have hT' : ∀ (k : Nat) (e : EntL), P.T[k]? = some e → chkK P e.a e.rx e.rd e.zi body (entryL P k e) e.B 0 = true :=
    fun k e he => by have := labelsK_spec hT k e he; rwa [Nat.zero_add] at this
  intro N W₁ hr
  obtain ⟨t, t1, t2⟩ := chkK_sound hnt hbody hT' N (hT' k e he) hρ hB hz hr
  exact ⟨t, by omega, t2⟩

theorem cheap_mainK {P : ParL} (hnt : tbl.length = P.nt) {body main : WCode} (hbody : tbl[P.idx]? = some (true, body))
    (hT : labelsK P body P.T 0 = true) {n₀ lj s k : Nat} {w1 : W} (hstart : startL P main n₀ lj = some (s, k, w1)) {e : EntL}
    (he : P.T[k]? = some e) {ρ₀ : List W} (hn : ρ₀.length = n₀) (hB : InL e.B ⟨w1, 0, ρ₀[lj]?.getD 0⟩) (m : WMem) :
    Cheap tbl (s + (e.a + e.rx * w1.toNat + e.rd * (LP.mk w1 0 (ρ₀[lj]?.getD 0)).d)) (.run main ρ₀ [], m) := by
  unfold startL at hstart
  split at hstart
  · rename_i s' fA wsA hl
    split at hstart
    · rename_i l k' hf h0
      split at hstart
      · rename_i e' he'
        split at hstart
        · rename_i w1' hp1 hp2
          split at hstart
          · rename_i hcond
            simp only [Option.some.injEq, Prod.mk.injEq] at hstart
            obtain ⟨rfl, rfl, rfl⟩ := hstart
            have hee : e = e' := by rw [he] at he'; exact Option.some.inj he'
            subst hee
            intro N W₁ hr
            have hρ := mainL_holds (lj := lj) hn w1'
            obtain ⟨t, t1, t2⟩ := leadL_sound hnt hbody (p := ⟨w1', 0, ρ₀[lj]?.getD 0⟩)
              (B := e.a + e.rx * w1'.toNat + e.rd * (LP.mk w1' 0 (ρ₀[lj]?.getD 0)).d)
              (fun l₁ h => by have := holds_avL h 0 rfl; rw [hf] at this; rw [show l₁ = l from this]; exact hcond.1)
              (fun ws l₁ m hidx hws => cheap_labelK hnt hbody hT he
                (entryL_holds (by rw [← hws.length_eq]; exact hcond.2.1)
                  (fun w hw => by have := holds_avL hws 0 hw; rw [h0] at this; exact this)
                  (fun w hw => by have := holds_avL hws e.px hw; rw [hp1] at this; exact this)
                  (fun hz => by rw [hcond.2.2] at hz; cases hz)
                  (fun w hw => by have := holds_avL hws e.pl hw; rw [hp2] at this; exact this) hidx) hB (fun _ => rfl) m)
              main hl hρ hr
            exact ⟨t, by omega, t2⟩
          · cases hstart
        · cases hstart
      · cases hstart
    · cases hstart
  · cases hstart

end

end Brownfield.NSK
