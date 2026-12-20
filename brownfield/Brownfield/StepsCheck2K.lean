/-
  STATUS-vir row 1025 (PRICE-STEPS-ADLER-J), route step 1: StepsCheck2's checker with StepsCheckK's LET-BLOCKS and FAULT leaves.
  WRITTEN BY A SCRIPT (probes/steps2/mk_2k.py) from the texts of StepsCheck2.lean and StepsCheckK.lean: sections and
  renames only. GENERIC: names no program. StepsCheck2.lean is used as it is (its words, box, abstract values, rules and lemmas;
  `lead2`, `start2`, `lead2_sound` for the main code); StepsCheckK.lean is not imported; nothing is edited.
  A let-block is `letE c₁ c₂` whose first part c₁ is more than a return: it branches, loads, and returns, and c₂ runs on the words it
  returns put before the env of the letE (`stepW`: letE pushes (c₂, ρ), a ret with a frame pops it). StepsCheck2 refuses it.
  `chkK2` is `chk2` but for that case: it checks c₁ with `chkLet2`, whose `ret` hands its words to a continuation, here
  `fun ws B s => chkK2 … c₂ (ws ++ ρ) B s`. In a let-block's first part: a call is refused; a load at a NEGATIVE CONSTANT index is a
  FAULT leaf, only its price is checked (`stepW` needs 0 ≤ index, so the run ends there); a nested let-block is refused; anything else
  as `chk2`. StepsCheck2 learns nothing from a load, so a load keeps the box (K's `ldRef` and `zi` have no counterpart here).
  `chkLet2_sound`, `chkK2_sound`, `cheap_labelK2`, `cheap_mainK2`: as StepsCheck2's, the runs now from `.run c ρ [(c₂, ρ₂)]` inside one.
-/
import Brownfield.StepsCheck2

namespace Brownfield.NS2K
open VIRC S3 K7 Brownfield.NS Brownfield.NS2

/-- A negative constant: a load at it faults. -/
def negIdx2 : AV2 → Bool
  | .con c => decide (c.toInt < 0)
  | _ => false

theorem negIdx2_sound {p : W × W} {v : AV2} {w : W} (h : negIdx2 v = true) (hv : v.Holds p w) : w.toInt < 0 := by
  cases v <;> simp only [negIdx2, Bool.false_eq_true, decide_eq_true_eq] at h
  simp only [AV2.Holds] at hv
  rw [hv]; exact h

/-- A let-block's first part, its `ret` handing (the words, the box, the price) to `kont`. -/
def chkLet2 (P : Par2) (a rx ry : Nat) (kont : List AV2 → Box → Nat → Bool) (c : WCode) (ρ : List AV2) (B : Box)
    (s : Nat) : Bool :=
  match c with
  | .ret o => B.empty || (decide (s + cost P.nt (.ret o) ≤ low a rx ry B) && kont (evalA2 ρ o) B (s + cost P.nt (.ret o)))
  | .letE c₁ c₂ => B.empty ||
    match c₁ with
    | .ret o => decide (s + (7 + cost P.nt (.ret o)) ≤ low a rx ry B) &&
        chkLet2 P a rx ry kont c₂ (evalA2 ρ o ++ ρ) B (s + (7 + cost P.nt (.ret o)))
    | _ => false
  | .load off i c => B.empty ||
    (decide (s + cost P.nt (.load off i c) ≤ low a rx ry B) &&
      (negIdx2 (av2 (evalA2 ρ i) 0) ||
        chkLet2 P a rx ry kont c (.top :: ρ) B
          (s + cost P.nt (.load off i c))))
  | .store off i v c => B.empty ||
    (decide (s + cost P.nt (.store off i v c) ≤ low a rx ry B) &&
      chkLet2 P a rx ry kont c (.top :: .top :: ρ) B
        (s + cost P.nt (.store off i v c)))
  | .app _ _ => B.empty
  | .ite o c₁ c₂ => B.empty ||
    (decide (s + cost P.nt (.ite o c₁ c₂) ≤ low a rx ry B) &&
      chkLet2 P a rx ry kont c₁ ρ (refine2 true (av2 (evalA2 ρ o) 0) B) (s + cost P.nt (.ite o c₁ c₂)) &&
      chkLet2 P a rx ry kont c₂ ρ (refine2 false (av2 (evalA2 ρ o) 0) B) (s + cost P.nt (.ite o c₁ c₂)))
  | .case _ _ _ _ _ => false
  | .mop q os c => B.empty ||
    (decide (s + cost P.nt (.mop q os c) ≤ low a rx ry B) &&
      chkLet2 P a rx ry kont c (mopA2 P.w32 B q (evalA2 ρ (catOf os)) :: ρ) B (s + cost P.nt (.mop q os c)))
termination_by structural c

/-- `chk2`, with let-blocks. Every run of c, with the words ρ, (x, y) in B and the price s so far, stays within a + rx * x + ry * y. -/
def chkK2 (P : Par2) (a rx ry : Nat) : WCode → List AV2 → Box → Nat → Bool
  | .ret o, _, B, s => B.empty || decide (s + cost P.nt (.ret o) ≤ low a rx ry B)
  | .letE c₁ c₂, ρ, B, s => B.empty ||
    match c₁ with
    | .ret o => decide (s + (7 + cost P.nt (.ret o)) ≤ low a rx ry B) &&
        chkK2 P a rx ry c₂ (evalA2 ρ o ++ ρ) B (s + (7 + cost P.nt (.ret o)))
    | _ => decide (s + 7 ≤ low a rx ry B) &&
        chkLet2 P a rx ry (fun ws B' s' => chkK2 P a rx ry c₂ (ws ++ ρ) B' s') c₁ ρ B (s + 7)
  | .load off i c, ρ, B, s => B.empty ||
    (decide (s + cost P.nt (.load off i c) ≤ low a rx ry B) && chkK2 P a rx ry c (.top :: ρ) B (s + cost P.nt (.load off i c)))
  | .store off i v c, ρ, B, s => B.empty ||
    (decide (s + cost P.nt (.store off i v c) ≤ low a rx ry B) &&
      chkK2 P a rx ry c (.top :: .top :: ρ) B (s + cost P.nt (.store off i v c)))
  | .app f x, ρ, B, s => B.empty ||
    (decide (s + cost P.nt (.app f x) ≤ low a rx ry B) &&
      (match av2 (evalA2 ρ f) 0 with
        | .con l => decide (l.toNat = P.idx)
        | _ => false) && callOk2 P a rx ry (evalA2 ρ x) B (s + cost P.nt (.app f x)))
  | .ite o c₁ c₂, ρ, B, s => B.empty ||
    (decide (s + cost P.nt (.ite o c₁ c₂) ≤ low a rx ry B) &&
      chkK2 P a rx ry c₁ ρ (refine2 true (av2 (evalA2 ρ o) 0) B) (s + cost P.nt (.ite o c₁ c₂)) &&
      chkK2 P a rx ry c₂ ρ (refine2 false (av2 (evalA2 ρ o) 0) B) (s + cost P.nt (.ite o c₁ c₂)))
  | .case _ _ _ _ _, _, _, _ => false
  | .mop q os c, ρ, B, s => B.empty ||
    (decide (s + cost P.nt (.mop q os c) ≤ low a rx ry B) &&
      chkK2 P a rx ry c (mopA2 P.w32 B q (evalA2 ρ (catOf os)) :: ρ) B (s + cost P.nt (.mop q os c)))

/-- The checker accepts every label from k on. -/
def labelsK2 (P : Par2) (body : WCode) : List Ent2 → Nat → Bool
  | [], _ => true
  | e :: es, k => chkK2 P e.a e.rx e.ry body (entry2 P k e) e.B 0 && labelsK2 P body es (k + 1)

/-- The labels from k on that the checker does not accept: the controls name them. -/
def refusedK2 (P : Par2) (body : WCode) : List Ent2 → Nat → List Nat
  | [], _ => []
  | e :: es, k => (if chkK2 P e.a e.rx e.ry body (entry2 P k e) e.B 0 then [] else [k]) ++ refusedK2 P body es (k + 1)

/-! ## It is right -/

theorem chkLet2_cost {P : Par2} {a rx ry : Nat} {kont : List AV2 → Box → Nat → Bool} {c : WCode} {ρA : List AV2}
    {B : Box} {s : Nat} {p : W × W} (h : chkLet2 P a rx ry kont c ρA B s = true) (hB : B.In p) :
    s + cost P.nt c ≤ a + rx * p.1.toNat + ry * p.2.toNat := by
  have hx := low_le (a := a) (rx := rx) (ry := ry) hB
  have hn := Box.not_empty hB
  cases c with
  | case _ _ _ _ _ => simp [chkLet2] at h
  | app _ _ => simp [chkLet2, hn] at h
  | letE c₁ c₂ =>
    cases c₁ <;> simp only [chkLet2, hn, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true] at h
    have h7 : cost P.nt (.letE (.ret ‹_›) c₂) = 7 := rfl
    omega
  | _ =>
    simp only [chkLet2, hn, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at h
    omega

theorem chkK2_cost {P : Par2} {a rx ry : Nat} {c : WCode} {ρA : List AV2} {B : Box} {s : Nat} {p : W × W}
    (h : chkK2 P a rx ry c ρA B s = true) (hB : B.In p) : s + cost P.nt c ≤ a + rx * p.1.toNat + ry * p.2.toNat := by
  have hx := low_le (a := a) (rx := rx) (ry := ry) hB
  have hn := Box.not_empty hB
  cases c with
  | case _ _ _ _ _ => simp [chkK2] at h
  | letE c₁ c₂ =>
    have h7 : cost P.nt (.letE c₁ c₂) = 7 := rfl
    rw [h7]
    cases c₁ <;> simp only [chkK2, hn, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at h <;> omega
  | _ =>
    simp only [chkK2, hn, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at h
    omega

section
variable {tbl : Table}

/-- **chkLet2_sound.** Inside a let-block whose continuation is right for runs of fewer than N steps, an accepted first part's
    runs of N steps cost what the claim allows. -/
theorem chkLet2_sound {P : Par2} (hnt : tbl.length = P.nt) {a rx ry : Nat} {kont : List AV2 → Box → Nat → Bool}
    {c₂ : WCode} {ρo : List W} {p : W × W} :
    ∀ (N : Nat), (∀ n, n < N → ∀ (wsA : List AV2) (ws : List W) (B : Box) (s : Nat) (m : WMem) (W₁ : WSt × WMem),
        kont wsA B s = true → List.Forall₂ (AV2.Holds p) wsA ws → B.In p → WN tbl n (.run c₂ (ws ++ ρo) [], m) W₁ →
        ∃ t, s + t ≤ a + rx * p.1.toNat + ry * p.2.toNat ∧ WC tbl t (.run c₂ (ws ++ ρo) [], m) W₁) →
      ∀ {c : WCode} {ρA : List AV2} {ρ : List W} {B : Box} {s : Nat} {m : WMem} {W₁ : WSt × WMem},
      chkLet2 P a rx ry kont c ρA B s = true → List.Forall₂ (AV2.Holds p) ρA ρ → B.In p → 
      WN tbl N (.run c ρ [(c₂, ρo)], m) W₁ → ∃ t, s + t ≤ a + rx * p.1.toNat + ry * p.2.toNat ∧ WC tbl t (.run c ρ [(c₂, ρo)], m) W₁ := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro hk c ρA ρ B s m W₁ hc hρ hB hr
  have hcost := chkLet2_cost hc hB
  have hn := Box.not_empty hB
  have hlow := low_le (a := a) (rx := rx) (ry := ry) hB
  cases hr with
  | refl => exact ⟨0, by omega, .refl _⟩
  | step hs hr =>
    rename_i n W'
    have hs0 := hs
    cases c with
    | ret o =>
      simp only [chkLet2, hn, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hc
      simp only [stepW] at hs
      cases he : evalW ρ o with
      | ok ws =>
        simp only [he, Option.some.injEq] at hs; subst hs
        exact glue hnt hs0 (hk n (by omega) _ ws B _ m W₁ hc.2 (evalA2_sound hρ o he) hB hr)
      | ovf => simp only [he, Option.some.injEq] at hs; subst hs; exact glue hnt hs0 (ended rfl hr hcost)
      | bad => simp [he] at hs
    | letE c₁ c₃ =>
      cases c₁ <;> simp only [chkLet2, hn, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true] at hc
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
          have := ih n (by omega) (fun n' hn' => hk n' (by omega)) hc.2 (List.rel_append (evalA2_sound hρ o he) hρ) hB hr
          rw [h7, Nat.add_assoc s 7]; exact this
        · exact glue hnt hs1 (ended rfl hr (by omega))
    | load off i c =>
      simp only [chkLet2, hn, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at hc
      simp only [stepW] at hs
      split at hs
      · rename_i base len iw hb hl he
        split at hs
        · rename_i hin
          simp only [Option.some.injEq] at hs; subst hs
          rcases hc.2 with hneg | hc2
          · have hneg' := negIdx2_sound hneg (holds_head2 (evalA2_sound hρ i he))
            exact absurd hin.1 (by omega)
          · exact glue hnt hs0 (ih n (by omega) (fun n' hn' => hk n' (by omega)) hc2 (.cons trivial hρ) hB hr)
        · simp only [Option.some.injEq] at hs; subst hs; exact glue hnt hs0 (ended rfl hr hcost)
      · simp only [Option.some.injEq] at hs; subst hs; exact glue hnt hs0 (ended rfl hr hcost)
      · cases hs
    | store off i v c =>
      simp only [chkLet2, hn, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hc
      simp only [stepW] at hs
      split at hs
      · rename_i base len iw x hb hl he hv
        split at hs
        · rename_i hin
          simp only [Option.some.injEq] at hs; subst hs
          exact glue hnt hs0 (ih n (by omega) (fun n' hn' => hk n' (by omega)) hc.2 (.cons trivial (.cons trivial hρ)) hB hr)
        · simp only [Option.some.injEq] at hs; subst hs; exact glue hnt hs0 (ended rfl hr hcost)
      · simp only [Option.some.injEq] at hs; subst hs; exact glue hnt hs0 (ended rfl hr hcost)
      · simp only [Option.some.injEq] at hs; subst hs; exact glue hnt hs0 (ended rfl hr hcost)
      · cases hs
    | mop q os c =>
      simp only [chkLet2, hn, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hc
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
              (.cons (mopA2_sound (evalA2_sound hρ _ he) hd ha hB) hρ) hB hr)
    | case _ _ _ _ _ => simp [chkLet2] at hc
    | ite o c₁ c₃ =>
      simp only [chkLet2, hn, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hc
      simp only [stepW] at hs
      split at hs
      · rename_i w he
        have hw := holds_head2 (evalA2_sound hρ o he)
        split at hs
        · rename_i hw1; subst hw1
          simp only [Option.some.injEq] at hs; subst hs
          exact glue hnt hs0 (ih n (by omega) (fun n' hn' => hk n' (by omega)) hc.1.2 hρ (refine2_sound (t := true) hw hB) hr)
        · split at hs
          · rename_i hw0; subst hw0
            simp only [Option.some.injEq] at hs; subst hs
            exact glue hnt hs0 (ih n (by omega) (fun n' hn' => hk n' (by omega)) hc.2 hρ (refine2_sound (t := false) hw hB) hr)
          · cases hs
      · simp only [Option.some.injEq] at hs; subst hs; exact glue hnt hs0 (ended rfl hr hcost)
      · cases hs
    | app f y => simp [chkLet2, hn] at hc

/-- **chkK2_sound.** An accepted code's runs cost what the claim allows, if every label's code is accepted. -/
theorem chkK2_sound {P : Par2} (hnt : tbl.length = P.nt) {body : WCode} (hbody : tbl[P.idx]? = some (true, body))
    (hT : ∀ (k : Nat) (e : Ent2), P.T[k]? = some e → chkK2 P e.a e.rx e.ry body (entry2 P k e) e.B 0 = true) :
    ∀ (N : Nat) {c : WCode} {ρA : List AV2} {ρ : List W} {p : W × W} {B : Box} {s a rx ry : Nat} {m : WMem} {W₁ : WSt × WMem},
      chkK2 P a rx ry c ρA B s = true → List.Forall₂ (AV2.Holds p) ρA ρ → B.In p → WN tbl N (.run c ρ [], m) W₁ →
      ∃ t, s + t ≤ a + rx * p.1.toNat + ry * p.2.toNat ∧ WC tbl t (.run c ρ [], m) W₁ := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro c ρA ρ p B s a rx ry m W₁ hc hρ hB hr
  have hcost := chkK2_cost hc hB
  have hn := Box.not_empty hB
  have hlow := low_le (a := a) (rx := rx) (ry := ry) hB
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
      simp only [chkK2, hn, Bool.false_or] at hc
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
            have := ih n (by omega) hc.2 (List.rel_append (evalA2_sound hρ o he) hρ) hB hr
            rw [h7, Nat.add_assoc s 7]; exact this
          · exact glue hnt hs1 (ended rfl hr (by omega))
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        simp only [stepW, Option.some.injEq] at hs; subst hs
        refine glue hnt hs0 ?_
        rw [h7]
        exact chkLet2_sound (c₂ := c₂) (ρo := ρ) hnt n
          (fun n' hn' wsA ws B' s' m' W' hkt hws hB' hr' => ih n' (by omega) hkt (List.rel_append hws hρ) hB' hr')
          hc.2 hρ hB hr
    | load off i c =>
      simp only [chkK2, hn, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hc
      simp only [stepW] at hs
      (repeat' split at hs) <;> simp only [Option.some.injEq, reduceCtorEq] at hs <;> subst hs <;>
        first
        | exact glue hnt hs0 (ended rfl hr hcost)
        | exact glue hnt hs0 (ih n (by omega) hc.2 (.cons trivial hρ) hB hr)
    | store off i v c =>
      simp only [chkK2, hn, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hc
      simp only [stepW] at hs
      (repeat' split at hs) <;> simp only [Option.some.injEq, reduceCtorEq] at hs <;> subst hs <;>
        first
        | exact glue hnt hs0 (ended rfl hr hcost)
        | exact glue hnt hs0 (ih n (by omega) hc.2 (.cons trivial (.cons trivial hρ)) hB hr)
    | mop q os c =>
      simp only [chkK2, hn, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hc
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
            exact glue hnt hs0 (ih n (by omega) hc.2 (.cons (mopA2_sound (evalA2_sound hρ _ he) hd ha hB) hρ) hB hr)
    | case _ _ _ _ _ => simp [chkK2] at hc
    | ite o c₁ c₂ =>
      simp only [chkK2, hn, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hc
      simp only [stepW] at hs
      split at hs
      · rename_i w he
        have hw := holds_head2 (evalA2_sound hρ o he)
        split at hs
        · rename_i hw1; subst hw1
          simp only [Option.some.injEq] at hs; subst hs
          exact glue hnt hs0 (ih n (by omega) hc.1.2 hρ (refine2_sound (t := true) hw hB) hr)
        · split at hs
          · rename_i hw0; subst hw0
            simp only [Option.some.injEq] at hs; subst hs
            exact glue hnt hs0 (ih n (by omega) hc.2 hρ (refine2_sound (t := false) hw hB) hr)
          · cases hs
      · simp only [Option.some.injEq] at hs; subst hs; exact glue hnt hs0 (ended rfl hr hcost)
      · cases hs
    | app f y =>
      simp only [chkK2, hn, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨-, hl⟩, hcall⟩ := hc
      simp only [stepW] at hs
      split at hs
      · rename_i l ws hf hy
        have hlv := holds_head2 (evalA2_sound hρ f hf)
        have hidx : l.toNat = P.idx := by
          split at hl
          · rename_i l' hl'
            rw [hl'] at hlv
            rw [show l = l' from hlv]; exact of_decide_eq_true hl
          · cases hl
        rw [hidx, hbody] at hs
        simp only [Option.some.injEq] at hs; subst hs
        refine glue hnt hs0 ?_
        have hws := evalA2_sound hρ y hy
        obtain ⟨k, e, g0, ge, gn, gx, gy, c1, c2, c3, c4⟩ := callOk2_spec hcall
        obtain ⟨x', hx1, hx2, hx3, hx4⟩ := coord_val (j := false) (pos := e.px) gx hB (fun w hw => holds_av2 hws e.px hw)
        obtain ⟨y', hy1, hy2, hy3, hy4⟩ := coord_val (j := true) (pos := e.py) gy hB (fun w hw => holds_av2 hws e.py hw)
        have hent : List.Forall₂ (AV2.Holds (x', y')) (entry2 P k.toNat e) (ws ++ [l]) :=
          entry2_holds (by rw [← hws.length_eq]; exact gn)
            (fun w hw => by have := holds_av2 hws 0 hw; rw [g0] at this; exact this)
            hx1 (fun _ => hy1) hidx
        have hB2 : e.B.In (x', y') := ⟨hx2, hx3, hy2, hy3⟩
        obtain ⟨t, t1, t2⟩ := ih n (by omega) (hT _ e ge) hent hB2 hr
        have hB3 := hB
        obtain ⟨b1, b2, b3, b4⟩ := hB3
        have hin := fits_inside gx gy c1 c2 c3 c4 b1 b2 b3 b4
        simp only [Ent2.rate] at hx4 hy4
        dsimp only at t1
        exact ⟨t, by omega, t2⟩
      · simp only [Option.some.injEq] at hs; subst hs; exact glue hnt hs0 (ended rfl hr hcost)
      · simp only [Option.some.injEq] at hs; subst hs; exact glue hnt hs0 (ended rfl hr hcost)
      · cases hs

theorem labelsK2_spec {P : Par2} {body : WCode} : ∀ {es : List Ent2} {k : Nat}, labelsK2 P body es k = true → ∀ (i : Nat) (e : Ent2),
    es[i]? = some e → chkK2 P e.a e.rx e.ry body (entry2 P (k + i) e) e.B 0 = true
  | [], _, _, i, e, he => by simp at he
  | e₀ :: es, k, h, i, e, he => by
    simp only [labelsK2, Bool.and_eq_true] at h
    cases i with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at he; subst he; exact h.1
    | succ i =>
      have := labelsK2_spec h.2 i e (by simpa using he)
      rw [show k + (i + 1) = k + 1 + i by omega]; exact this

/-- **cheap_labelK2.** If the checker accepts every label, then from label k, with (x, y) in its box, every run costs at most
    a + rx * x + ry * y. -/
theorem cheap_labelK2 {P : Par2} (hnt : tbl.length = P.nt) {body : WCode} (hbody : tbl[P.idx]? = some (true, body))
    (hT : labelsK2 P body P.T 0 = true) {k : Nat} {e : Ent2} (he : P.T[k]? = some e) {p : W × W} {ρ : List W}
    (hρ : List.Forall₂ (AV2.Holds p) (entry2 P k e) ρ) (hB : e.B.In p) (m : WMem) :
    Cheap tbl (e.a + e.rx * p.1.toNat + e.ry * p.2.toNat) (.run body ρ [], m) := by
  have hT' : ∀ (k : Nat) (e : Ent2), P.T[k]? = some e → chkK2 P e.a e.rx e.ry body (entry2 P k e) e.B 0 = true :=
    fun k e he => by have := labelsK2_spec hT k e he; rwa [Nat.zero_add] at this
  intro N W₁ hr
  obtain ⟨t, t1, t2⟩ := chkK2_sound hnt hbody hT' N (hT' k e he) hρ hB hr
  exact ⟨t, by omega, t2⟩

/-! ## The whole program -/

/-- **cheap_mainK2.** The bound for a whole program: the main code's price, and the claim of its first label at its first (x, y). -/
theorem cheap_mainK2 {P : Par2} (hnt : tbl.length = P.nt) {body main : WCode} (hbody : tbl[P.idx]? = some (true, body))
    (hT : labelsK2 P body P.T 0 = true) {n₀ s k : Nat} {w1 w2 : W} (hstart : start2 P main n₀ = some (s, k, w1, w2)) {e : Ent2}
    (he : P.T[k]? = some e) (hB : e.B.In (w1, w2)) {ρ₀ : List W} (hn : ρ₀.length = n₀) (m : WMem) :
    Cheap tbl (s + (e.a + e.rx * w1.toNat + e.ry * w2.toNat)) (.run main ρ₀ [], m) := by
  unfold start2 at hstart
  split at hstart
  · rename_i s' fA wsA hl
    split at hstart
    · rename_i l k' hf h0
      split at hstart
      · rename_i e' he'
        split at hstart
        · rename_i w1' w2' hp1 hp2
          split at hstart
          · rename_i hcond
            simp only [Option.some.injEq, Prod.mk.injEq] at hstart
            obtain ⟨rfl, rfl, rfl, rfl⟩ := hstart
            have hee : e = e' := by rw [he] at he'; exact Option.some.inj he'
            subst hee
            intro N W₁ hr
            have hρ : List.Forall₂ (AV2.Holds (w1', w2')) (List.replicate n₀ .top) ρ₀ := by
              subst hn
              clear hl hr
              induction ρ₀ with
              | nil => exact .nil
              | cons _ _ ih => exact .cons trivial ih
            obtain ⟨t, t1, t2⟩ := lead2_sound hnt hbody (p := (w1', w2')) (B := e.a + e.rx * w1'.toNat + e.ry * w2'.toNat)
              (fun l₁ h => by have := holds_av2 h 0 rfl; rw [hf] at this; rw [show l₁ = l from this]; exact hcond.1)
              (fun ws l₁ m hidx hws => cheap_labelK2 hnt hbody hT he
                (entry2_holds (by rw [← hws.length_eq]; exact hcond.2)
                  (fun w hw => by have := holds_av2 hws 0 hw; rw [h0] at this; exact this)
                  (fun w hw => by have := holds_av2 hws e.px hw; rw [hp1] at this; exact this)
                  (fun _ w hw => by have := holds_av2 hws e.py hw; rw [hp2] at this; exact this) hidx) hB m)
              main hl hρ hr
            exact ⟨t, by omega, t2⟩
          · cases hstart
        · cases hstart
      · cases hstart
    · cases hstart
  · cases hstart

end

end Brownfield.NS2K

#print axioms Brownfield.NS2K.chkK2_sound
#print axioms Brownfield.NS2K.cheap_mainK2
