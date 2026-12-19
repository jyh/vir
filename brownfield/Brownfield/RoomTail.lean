/-
  STATUS-vir row 991, addendum 2 (PREDICTIONS-TOTAL-OF): NO "OUT OF ROOM" for a compiled dispatcher. GENERIC: names no program.
  Every x86 theorem of the layer ends in an alternative: the program stops out of room (`ResWhy`: ENV or STACK is full). T's programs
  are loops written as tail calls: each block ends in a call of the dispatcher, with no frame pending. So the room in use goes back to
  one state's width at every call, and a bound on the code of ONE block bounds every run, however long. Here:
  - `tailOnly A c`: c calls into the table only in tail position, with at most A words of argument;
  - `roomy A E F tbl main n`: main and every table entry are of that form, and the static measures of S3/ResFree.lean (`envM`, `frD`)
    are at most E words of ENV and F frames. A Boolean: the kernel evaluates it on a program's code;
  - `roomy_noRes`: if it is true, no state of any word run from main has a reason to stop out of room, given 8·E bytes of ENV and
    16·(F + 2) + 8 bytes of STACK.
  `s3/S3/ResFree.lean` (an EMPTY table) is imported and not edited. `Within` and `Safe` are K7/RoomRun.lean's, whose `safe_static` has
  code with no call at all; this file is for a table that calls itself.
-/
import S3.ResFree
import Lean.Elab.Tactic

namespace Brownfield.RT
open VIRC S3

/-- Code that makes no call into the table. -/
def noCall : WCode → Bool
  | .ret _ => true
  | .letE a b => noCall a && noCall b
  | .load _ _ k => noCall k
  | .store _ _ _ k => noCall k
  | .app _ _ => false
  | .ite _ a b => noCall a && noCall b
  | .case _ _ _ a b => noCall a && noCall b
  | .mop _ _ k => noCall k

/-- Code that calls into the table only in tail position, with at most A words of argument. -/
def tailOnly (A : Nat) : WCode → Bool
  | .ret _ => true
  | .letE a b => noCall a && tailOnly A b
  | .load _ _ k => tailOnly A k
  | .store _ _ _ k => tailOnly A k
  | .app _ x => decide (wid x ≤ A)
  | .ite _ a b => tailOnly A a && tailOnly A b
  | .case _ _ _ a b => tailOnly A a && tailOnly A b
  | .mop _ _ k => tailOnly A k

theorem tail_of_noCall {A : Nat} : ∀ {c : WCode}, noCall c = true → tailOnly A c = true
  | .ret _, _ => rfl
  | .letE a b, h => by
      simp only [noCall, Bool.and_eq_true] at h
      simp only [tailOnly, Bool.and_eq_true]; exact ⟨h.1, tail_of_noCall h.2⟩
  | .load _ _ k, h => tail_of_noCall (c := k) h
  | .store _ _ _ k, h => tail_of_noCall (c := k) h
  | .app _ _, h => by simp [noCall] at h
  | .ite _ a b, h => by
      simp only [noCall, Bool.and_eq_true] at h
      simp only [tailOnly, Bool.and_eq_true]; exact ⟨tail_of_noCall h.1, tail_of_noCall h.2⟩
  | .case _ _ _ a b, h => by
      simp only [noCall, Bool.and_eq_true] at h
      simp only [tailOnly, Bool.and_eq_true]; exact ⟨tail_of_noCall h.1, tail_of_noCall h.2⟩
  | .mop _ _ k, h => tail_of_noCall (c := k) h

/-- A running code and its pending frames: only the outermost of them may call. -/
def Tails (A : Nat) : WCode → List (WCode × List W) → Prop
  | c, [] => tailOnly A c = true
  | c, (c', _) :: k => noCall c = true ∧ Tails A c' k

/-- A part c₁ of a code c may take its place. -/
theorem tails_sub {A : Nat} {c c₁ : WCode} (h1 : noCall c = true → noCall c₁ = true) (h2 : tailOnly A c = true → tailOnly A c₁ = true) :
    ∀ {k : List (WCode × List W)}, Tails A c k → Tails A c₁ k
  | [], h => h2 h
  | _ :: _, h => ⟨h1 h.1, h.2⟩

/-- A step that is not a call keeps the form. -/
theorem tails_step {A : Nat} {tbl : Table} {c c' : WCode} {ρ ρ' : List W} {k k' : List (WCode × List W)} {m m' : WMem}
    (hc : ∀ f x, c ≠ .app f x) (hk : Tails A c k) (h : stepW tbl (.run c ρ k, m) = some (.run c' ρ' k', m')) : Tails A c' k' := by
  cases c with
  | ret o =>
    simp only [stepW] at h
    split at h
    · simp at h
    · injrun h; exact hk.2
    · simp at h
    · simp at h
  | letE a b =>
    simp only [stepW] at h
    injrun h
    cases k with
    | nil =>
      have hk' : tailOnly A (.letE a b) = true := hk
      simp only [tailOnly, Bool.and_eq_true] at hk'
      exact ⟨hk'.1, hk'.2⟩
    | cons f k =>
      have h1 := hk.1
      simp only [noCall, Bool.and_eq_true] at h1
      exact ⟨h1.1, h1.2, hk.2⟩
  | load off idx kc =>
    simp only [stepW] at h
    split at h
    · split at h
      · injrun h; exact tails_sub (c := .load off idx kc) (c₁ := kc) (fun h => h) (fun h => h) hk
      · simp at h
    · simp at h
    · simp at h
  | store off idx v kc =>
    simp only [stepW] at h
    split at h
    · split at h
      · injrun h; exact tails_sub (c := .store off idx v kc) (c₁ := kc) (fun h => h) (fun h => h) hk
      · simp at h
    · simp at h
    · simp at h
    · simp at h
  | app f x => exact absurd rfl (hc f x)
  | ite o a b =>
    have s1 : Tails A a k := tails_sub (fun h => by simp only [noCall, Bool.and_eq_true] at h; exact h.1)
      (fun h => by simp only [tailOnly, Bool.and_eq_true] at h; exact h.1) hk
    have s2 : Tails A b k := tails_sub (fun h => by simp only [noCall, Bool.and_eq_true] at h; exact h.2)
      (fun h => by simp only [tailOnly, Bool.and_eq_true] at h; exact h.2) hk
    simp only [stepW] at h
    split at h
    · split at h
      · injrun h; exact s1
      · split at h
        · injrun h; exact s2
        · simp at h
    · simp at h
    · simp at h
  | case o n₁ n₂ a b =>
    have s1 : Tails A a k := tails_sub (fun h => by simp only [noCall, Bool.and_eq_true] at h; exact h.1)
      (fun h => by simp only [tailOnly, Bool.and_eq_true] at h; exact h.1) hk
    have s2 : Tails A b k := tails_sub (fun h => by simp only [noCall, Bool.and_eq_true] at h; exact h.2)
      (fun h => by simp only [tailOnly, Bool.and_eq_true] at h; exact h.2) hk
    simp only [stepW] at h
    split at h
    · split at h
      · injrun h; exact s1
      · split at h
        · injrun h; exact s2
        · simp at h
    · simp at h
    · simp at h
  | mop q os kc =>
    simp only [stepW] at h
    split at h
    · split at h
      · split at h
        · injrun h; exact tails_sub (c := .mop q os kc) (c₁ := kc) (fun h => h) (fun h => h) hk
        · simp at h
      · simp at h
    · simp at h
    · simp at h

/-- A code that is not a call steps as it does with no table. -/
theorem step_noTable {tbl : Table} {c : WCode} (hc : ∀ f x, c ≠ .app f x) (ρ : List W) (k : List (WCode × List W)) (m : WMem) :
    stepW tbl (.run c ρ k, m) = stepW [] (.run c ρ k, m) := by
  cases c <;> first | rfl | exact absurd rfl (hc _ _)

/-- A call enters a table entry with the words of its argument, and at most one more; the frames and the memory stay. -/
theorem app_step {tbl : Table} {f x : WOpd} {c' : WCode} {ρ ρ' : List W} {k k' : List (WCode × List W)} {m m' : WMem}
    (h : stepW tbl (.run (.app f x) ρ k, m) = some (.run c' ρ' k', m')) :
    ∃ r, (r, c') ∈ tbl ∧ ρ'.length ≤ wid x + 1 ∧ k' = k := by
  simp only [stepW] at h
  split at h
  · rename_i l ws h1 h2
    have hw := evalW_length x ρ ws h2
    split at h
    · rename_i b h3
      injrun h
      exact ⟨false, List.mem_of_getElem? h3, by omega, rfl⟩
    · rename_i b h3
      injrun h
      exact ⟨true, List.mem_of_getElem? h3, by simp only [List.length_append, List.length_cons, List.length_nil]; omega, rfl⟩
    · simp at h
  · simp at h
  · simp at h
  · simp at h

/-- main and every entry of the table call only in tail position, and one block at a time needs at most E words of ENV and F frames. -/
def roomy (A E F : Nat) (tbl : Table) (main : WCode) (n : Nat) : Bool :=
  tailOnly A main && decide (envM main n ≤ E) && decide (frD main ≤ F) &&
    tbl.all fun e => tailOnly A e.2 && decide (envM e.2 (A + 1) ≤ E) && decide (frD e.2 ≤ F)

/-- Close `a = b` by the kernel alone: `roomy` of a program's code, its arguments left as variables. -/
elab "by_kernel" : tactic => do
  let g ← Lean.Elab.Tactic.getMainGoal
  let some (_, a, _) := (← Lean.instantiateMVars (← g.getType)).eq? | throwError "not an equation"
  g.assign (← Lean.Meta.mkEqRefl a)

/-- The widest argument of a call. -/
def argW : WCode → Nat
  | .ret _ => 0
  | .letE a b => max (argW a) (argW b)
  | .load _ _ k => argW k
  | .store _ _ _ k => argW k
  | .app _ x => wid x
  | .ite _ a b => max (argW a) (argW b)
  | .case _ _ _ a b => max (argW a) (argW b)
  | .mop _ _ k => argW k

/-- The three numbers of a program, to be printed: A, E and F. -/
def rooms (tbl : Table) (main : WCode) (n : Nat) : Nat × Nat × Nat :=
  let A := tbl.foldl (fun a e => max a (argW e.2)) (argW main)
  (A, tbl.foldl (fun a e => max a (envM e.2 (A + 1))) (envM main n), tbl.foldl (fun a e => max a (frD e.2)) (frD main))

/-- **roomy_run.** Every run state of every word run from main holds at most E words of ENV, with the growth of its next step, and at
    most F frames. -/
theorem roomy_run {A E F : Nat} {tbl : Table} {main : WCode} {ρ₀ : List W} (h : roomy A E F tbl main ρ₀.length = true) {m : WMem} :
    ∀ {n : Nat} {c ρ k m'}, WN tbl n (.run main ρ₀ [], m) (.run c ρ k, m') → ρ.length + kSize k + grow c ≤ E ∧ k.length ≤ F := by
  simp only [roomy, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hm1, hm2⟩, hm3⟩, hT⟩ := h
  suffices H : ∀ (n : Nat) (c : WCode) (ρ : List W) (k : List (WCode × List W)) (m : WMem) (c' : WCode) (ρ' : List W)
      (k' : List (WCode × List W)) (m' : WMem), Tails A c k → topM c ρ.length k ≤ E → topF c k ≤ F →
      WN tbl n (.run c ρ k, m) (.run c' ρ' k', m') → topM c' ρ'.length k' ≤ E ∧ topF c' k' ≤ F by
    intro n c ρ k m' hr
    obtain ⟨h1, h2⟩ := H n main ρ₀ [] m c ρ k m' hm1 hm2 hm3 hr
    obtain ⟨s1, s2⟩ := size_le_top c ρ k
    exact ⟨by omega, by omega⟩
  intro n
  induction n with
  | zero =>
    intro c ρ k m c' ρ' k' m' _ hE hF hr
    cases hr; exact ⟨hE, hF⟩
  | succ n ih =>
    intro c ρ k m c' ρ' k' m' hk hE hF hr
    cases hr with
    | step hs hr =>
      rename_i Wb
      obtain ⟨st, mb⟩ := Wb
      cases st with
      | run cb ρb kb =>
        by_cases hc : ∃ f x, c = .app f x
        · obtain ⟨f, x, rfl⟩ := hc
          obtain ⟨r, hmem, hlen, rfl⟩ := app_step hs
          cases kb with
          | cons fr kb => exact absurd hk.1 (by simp [noCall])
          | nil =>
            have hx : wid x ≤ A := by
              have hk' : tailOnly A (.app f x) = true := hk
              simpa only [tailOnly, decide_eq_true_eq] using hk'
            obtain ⟨⟨t1, t2⟩, t3⟩ := hT _ hmem
            have hle := envM_mono cb (show ρb.length ≤ A + 1 by omega)
            exact ih cb ρb [] mb c' ρ' k' m' t1 (show envM cb ρb.length ≤ E from le_trans hle t2) t3 hr
        · have hc' : ∀ f x, c ≠ .app f x := fun f x h => hc ⟨f, x, h⟩
          have hk' := tails_step hc' hk hs
          rw [step_noTable hc'] at hs
          obtain ⟨a1, a2⟩ := top_step hs
          exact ih cb ρb kb mb c' ρ' k' m' hk' (by omega) (by omega) hr
      | done ws => cases hr with | step hs' _ => simp [stepW] at hs'
      | fault => cases hr with | step hs' _ => simp [stepW] at hs'
      | ovf => cases hr with | step hs' _ => simp [stepW] at hs'

/-- **roomy_noRes.** Room for the program's two numbers leaves no reason to stop out of room, at any step of any run. The number of
    argument words is an equation of its own, so that no unifier has to compute `roomy`. -/
theorem roomy_noRes {A E F n : Nat} {tbl : Table} {main : WCode} {ρ₀ : List W} (h : roomy A E F tbl main n = true)
    (hn : ρ₀.length = n) {L : Lay3}
    (hE : 8 * E ≤ L.env0.toNat - L.envLo.toNat) (hS : 16 * (F + 2) + 8 ≤ L.rsp0.toNat + 8 - L.stkLo.toNat) {m : WMem} :
    ∀ j Wr, WN tbl j (.run main ρ₀ [], m) Wr → ¬ ResWhy L Wr.1 := by
  subst hn
  intro j Wr hr
  obtain ⟨st, m'⟩ := Wr
  cases st with
  | run c ρ k =>
    obtain ⟨h1, h2⟩ := roomy_run h hr
    simp only [ResWhy, EnvOver, StkOver, List.length_cons]
    omega
  | _ => simp [ResWhy]

end Brownfield.RT

#print axioms Brownfield.RT.roomy_run
#print axioms Brownfield.RT.roomy_noRes
