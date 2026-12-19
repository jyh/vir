/-
  STATUS-vir row 997 (PREDICTIONS-PARAMS): ONE PROGRAM FOR ALL CALLS. GENERIC: names no program.
  In the theorems of the layer a scalar argument of the C function is an immediate in the code. Here the caller passes it as a word BEHIND the first environment.
  The newest word of an environment comes first and an operand counts from the front, so words behind it disturb nothing.
  - `inC xs d P`: P with the words xs put in as immediates where P reads behind an environment of d words;
  - `okC n d P`: a Boolean on P: the depth is known at every place, and every read lies wholly before or wholly among the n words behind;
  - `rel_step`: a run of P with xs behind the environment and a run of `inC xs d P` without them go in step, stuck states included (`Rel`). After a jump into the
    table the two are equal;
  - `s3_refines_sem`: the lowering for any program whose reached states meet its conditions;
  - `compile_x86_mem_fn`, `compile_x86_noovf_fn`: G_mem and G for P, P being such that `inC` gives the compiled program after the pass of FieldReads.lean.
-/
import Brownfield.FieldReadsAll

namespace Brownfield.PA
open VIRC VIRL1 VIRL2 X86 S3 Brownfield.NS Brownfield.FR

/-! ## The program with its arguments put in -/

def inO (xs : List W) (d : Nat) : WOpd → WOpd
  | .slice off len => if off + len ≤ d then .slice off len else .imm ((xs.drop (off - d)).take len)
  | .imm ws => .imm ws
  | .arith op a b => .arith op (inO xs d a) (inO xs d b)
  | .bnot a => .bnot (inO xs d a)
  | .cat a b => .cat (inO xs d a) (inO xs d b)
  | .take n a => .take n (inO xs d a)
  | .drop n a => .drop n (inO xs d a)
  | .tag t pad a => .tag t pad (inO xs d a)

def inC (xs : List W) : Nat → WCode → WCode
  | d, .ret o => .ret (inO xs d o)
  | d, .letE a b => .letE (inC xs d a) (inC xs (rW a + d) b)
  | d, .load off i k => .load off (inO xs d i) (inC xs (d + 1) k)
  | d, .store off i v k => .store off (inO xs d i) (inO xs d v) (inC xs (d + 2) k)
  | d, .app f x => .app (inO xs d f) (inO xs d x)
  | d, .ite o a b => .ite (inO xs d o) (inC xs d a) (inC xs d b)
  | d, .case o n₁ n₂ a b => .case (inO xs d o) n₁ n₂ (inC xs (n₁ + d) a) (inC xs (n₂ + d) b)
  | d, .mop q os k => .mop q (os.map (inO xs d)) (inC xs (d + 1) k)

def okO (n d : Nat) : WOpd → Bool
  | .slice off len => decide (off + len ≤ d) || (decide (d ≤ off) && decide (off + len ≤ d + n))
  | .imm _ => true
  | .arith _ a b => okO n d a && okO n d b
  | .bnot a => okO n d a
  | .cat a b => okO n d a && okO n d b
  | .take _ a => okO n d a
  | .drop _ a => okO n d a
  | .tag _ _ a => okO n d a

/-- c returns w words at every end, and calls nothing. -/
def uni (w : Nat) : WCode → Bool
  | .ret o => decide (wid o = w)
  | .letE _ b => uni w b
  | .load _ _ k => uni w k
  | .store _ _ _ k => uni w k
  | .app _ _ => false
  | .ite _ a b => uni w a && uni w b
  | .case _ _ _ a b => uni w a && uni w b
  | .mop _ _ k => uni w k

def okC (n : Nat) : Nat → WCode → Bool
  | d, .ret o => okO n d o
  | d, .letE a b => okC n d a && uni (rW a) a && okC n (rW a + d) b
  | d, .load off i k => decide (off + 2 ≤ d) && okO n d i && okC n (d + 1) k
  | d, .store off i v k => decide (off + 2 ≤ d) && okO n d i && okO n d v && okC n (d + 2) k
  | d, .app f x => okO n d f && okO n d x
  | d, .ite o a b => okO n d o && okC n d a && okC n d b
  | d, .case o n₁ n₂ a b => okO n d o && decide (n₁ + 1 ≤ wid o) && decide (n₂ + 1 ≤ wid o) && okC n (n₁ + d) a && okC n (n₂ + d) b
  | d, .mop _ os k => os.all (okO n d) && okC n (d + 1) k

/-! ## Finding P: the immediates that are marker values become reads behind the environment. Nothing is proved of it, and nothing rests on it. -/

def outO (ms : List W) (d : Nat) : WOpd → WOpd
  | .slice off len => .slice off len
  | .imm [w] => match ms.idxOf? w with
    | some i => .slice (d + i) 1
    | none => .imm [w]
  | .imm ws => .imm ws
  | .arith op a b => .arith op (outO ms d a) (outO ms d b)
  | .bnot a => .bnot (outO ms d a)
  | .cat a b => .cat (outO ms d a) (outO ms d b)
  | .take n a => .take n (outO ms d a)
  | .drop n a => .drop n (outO ms d a)
  | .tag t pad a => .tag t pad (outO ms d a)

def outC (ms : List W) : Nat → WCode → WCode
  | d, .ret o => .ret (outO ms d o)
  | d, .letE a b => .letE (outC ms d a) (outC ms (rW a + d) b)
  | d, .load off i k => .load off (outO ms d i) (outC ms (d + 1) k)
  | d, .store off i v k => .store off (outO ms d i) (outO ms d v) (outC ms (d + 2) k)
  | d, .app f x => .app (outO ms d f) (outO ms d x)
  | d, .ite o a b => .ite (outO ms d o) (outC ms d a) (outC ms d b)
  | d, .case o n₁ n₂ a b => .case (outO ms d o) n₁ n₂ (outC ms (n₁ + d) a) (outC ms (n₂ + d) b)
  | d, .mop q os k => .mop q (os.map (outO ms d)) (outC ms (d + 1) k)

/-! ## Operands -/

theorem inO_eval {xs ρ : List W} : ∀ o : WOpd, okO xs.length ρ.length o = true → evalW (ρ ++ xs) o = evalW ρ (inO xs ρ.length o)
  | .slice off len, h => by
    simp only [okO, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases h1 : off + len ≤ ρ.length
    · simp only [inO, if_pos h1, evalW, List.length_append, if_pos (show off + len ≤ ρ.length + xs.length by omega)]
      rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by rw [List.length_drop]; omega)]
    · obtain ⟨h2, h3⟩ := h.resolve_left h1
      simp only [inO, if_neg h1, evalW, List.length_append, if_pos h3]
      rw [List.drop_append, List.drop_eq_nil_of_le h2, List.nil_append]
  | .imm _, _ => rfl
  | .arith op a b, h => by
    simp only [okO, Bool.and_eq_true] at h; simp only [inO, evalW, inO_eval a h.1, inO_eval b h.2]
  | .bnot a, h => by simp only [inO, evalW, inO_eval a h]
  | .cat a b, h => by
    simp only [okO, Bool.and_eq_true] at h; simp only [inO, evalW, inO_eval a h.1, inO_eval b h.2]
  | .take _ a, h => by simp only [inO, evalW, inO_eval a h]
  | .drop _ a, h => by simp only [inO, evalW, inO_eval a h]
  | .tag _ _ a, h => by simp only [inO, evalW, inO_eval a h]

theorem inL_eval {xs ρ : List W} : ∀ os : List WOpd, os.all (okO xs.length ρ.length) = true →
    evalWL (ρ ++ xs) os = evalWL ρ (os.map (inO xs ρ.length))
  | [], _ => rfl
  | o :: os, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [List.map_cons, evalWL, inO_eval o h.1, inL_eval os h.2]

/-! ## Runs -/

/-- The frames of the two runs; w words come back to the first of them. -/
inductive Fr (xs : List W) : Nat → List (WCode × List W) → List (WCode × List W) → Prop
  | nil (w : Nat) : Fr xs w [] []
  | cons {w w' d : Nat} {c : WCode} {ρ : List W} {k k' : List (WCode × List W)} : w + ρ.length = d → okC xs.length d c = true →
      (k = [] ∨ uni w' c = true) → Fr xs w' k k' → Fr xs w ((inC xs d c, ρ) :: k) ((c, ρ ++ xs) :: k')

/-- A state with the arguments put in, and one with xs behind its environments; or twice the same state. -/
inductive Rel (xs : List W) : WSt → WSt → Prop
  | run {w d : Nat} {c : WCode} {ρ : List W} {k k' : List (WCode × List W)} : ρ.length = d → okC xs.length d c = true →
      (k = [] ∨ uni w c = true) → Fr xs w k k' → Rel xs (.run (inC xs d c) ρ k) (.run c (ρ ++ xs) k')
  | same (s : WSt) : Rel xs s s

variable {tbl : Table} {xs : List W}

theorem get_front {ρ : List W} {off : Nat} (h : off + 2 ≤ ρ.length) :
    ∃ a b, ρ[off]? = some a ∧ ρ[off + 1]? = some b ∧ (ρ ++ xs)[off]? = some a ∧ (ρ ++ xs)[off + 1]? = some b :=
  ⟨ρ[off], ρ[off + 1], List.getElem?_eq_getElem _, List.getElem?_eq_getElem _,
    (List.getElem?_append_left (by omega)).trans (List.getElem?_eq_getElem _), (List.getElem?_append_left (by omega)).trans (List.getElem?_eq_getElem _)⟩

/-- **rel_step.** Two related states have no step, both, or steps to related states with one memory. -/
theorem rel_step {s t : WSt} (h : Rel xs s t) (m : WMem) : (stepW tbl (s, m) = none ∧ stepW tbl (t, m) = none) ∨
    ∃ s' t' m', stepW tbl (s, m) = some (s', m') ∧ stepW tbl (t, m) = some (t', m') ∧ Rel xs s' t' := by
  have twice : ∀ s : WSt, (stepW tbl (s, m) = none ∧ stepW tbl (s, m) = none) ∨
      ∃ s' t' m', stepW tbl (s, m) = some (s', m') ∧ stepW tbl (s, m) = some (t', m') ∧ Rel xs s' t' := fun s => by
    cases hs : stepW tbl (s, m) with
    | none => exact .inl ⟨rfl, rfl⟩
    | some r => exact .inr ⟨r.1, r.1, r.2, rfl, rfl, .same _⟩
  cases h with
  | same => exact twice s
  | @run w d c ρ k k' hd hok hu hk =>
    subst hd
    cases c with
    | ret o =>
      have e := inO_eval (xs := xs) (ρ := ρ) o hok
      simp only [inC, stepW, e]
      cases hv : evalW ρ (inO xs ρ.length o) with
      | bad => exact .inl ⟨rfl, rfl⟩
      | ovf => exact .inr ⟨_, _, _, rfl, rfl, .same _⟩
      | ok ws =>
        cases hk with
        | nil => exact .inr ⟨_, _, _, rfl, rfl, .same _⟩
        | @cons _ w' d' c₂ ρ₂ k₂ k₂' hd' hok' hu' hk' =>
          have hw : ws.length = w := by
            have h1 := evalW_length o _ ws (e.trans hv)
            have h2 := hu.resolve_left (by simp)
            simp only [uni, decide_eq_true_eq] at h2
            omega
          refine .inr ⟨_, _, _, rfl, rfl, ?_⟩
          rw [← List.append_assoc]
          exact .run (by rw [List.length_append]; omega) hok' hu' hk'
    | letE a b =>
      simp only [okC, Bool.and_eq_true] at hok
      exact .inr ⟨_, _, _, rfl, rfl, .run rfl hok.1.1 (.inr hok.1.2) (.cons rfl hok.2 hu hk)⟩
    | load off i c =>
      simp only [okC, Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨a, b, h1, h2, h3, h4⟩ := get_front (xs := xs) hok.1.1
      simp only [inC, stepW, h1, h2, h3, h4, inO_eval i hok.1.2]
      rcases evalW ρ (inO xs ρ.length i) with ws | _ | _
      · rcases ws with _ | ⟨x, _ | ⟨y, ws⟩⟩
        · exact .inl ⟨rfl, rfl⟩
        · simp only
          split
          · exact .inr ⟨_, _, _, rfl, rfl, .run (ρ := _ :: ρ) rfl hok.2 hu hk⟩
          · exact .inr ⟨_, _, _, rfl, rfl, .same _⟩
        · exact .inl ⟨rfl, rfl⟩
      · exact .inr ⟨_, _, _, rfl, rfl, .same _⟩
      · exact .inl ⟨rfl, rfl⟩
    | store off i v c =>
      simp only [okC, Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨a, b, h1, h2, h3, h4⟩ := get_front (xs := xs) hok.1.1.1
      simp only [inC, stepW, h1, h2, h3, h4, inO_eval i hok.1.1.2, inO_eval v hok.1.2]
      rcases evalW ρ (inO xs ρ.length i) with ws | _ | _
      · rcases ws with _ | ⟨x, _ | ⟨y, ws⟩⟩ <;> rcases evalW ρ (inO xs ρ.length v) with vs | _ | _ <;>
          first
            | exact .inl ⟨rfl, rfl⟩
            | exact .inr ⟨_, _, _, rfl, rfl, .same _⟩
            | (rcases vs with _ | ⟨x', _ | ⟨y', vs⟩⟩ <;>
                first
                  | exact .inl ⟨rfl, rfl⟩
                  | (simp only
                     split
                     · exact .inr ⟨_, _, _, rfl, rfl, .run (ρ := _ :: _ :: ρ) rfl hok.2 hu hk⟩
                     · exact .inr ⟨_, _, _, rfl, rfl, .same _⟩))
      · exact .inr ⟨_, _, _, rfl, rfl, .same _⟩
      · rcases evalW ρ (inO xs ρ.length v) with vs | _ | _ <;> first | exact .inl ⟨rfl, rfl⟩ | exact .inr ⟨_, _, _, rfl, rfl, .same _⟩
    | app f x =>
      simp only [okC, Bool.and_eq_true] at hok
      obtain rfl : k = [] := hu.resolve_right (by simp [uni])
      cases hk
      have e : stepW tbl (.run (.app f x) (ρ ++ xs) [], m) = stepW tbl (.run (inC xs ρ.length (.app f x)) ρ [], m) := by
        simp only [inC, stepW, inO_eval f hok.1, inO_eval x hok.2]
      rw [e]
      cases hs : stepW tbl (.run (inC xs ρ.length (.app f x)) ρ [], m) with
      | none => exact .inl ⟨rfl, rfl⟩
      | some r => exact .inr ⟨r.1, r.1, r.2, rfl, rfl, .same _⟩
    | ite o a b =>
      simp only [okC, Bool.and_eq_true] at hok
      simp only [uni, Bool.and_eq_true] at hu
      simp only [inC, stepW, inO_eval o hok.1.1]
      rcases evalW ρ (inO xs ρ.length o) with ws | _ | _
      · rcases ws with _ | ⟨x, _ | ⟨y, ws⟩⟩
        · exact .inl ⟨rfl, rfl⟩
        · simp only
          split
          · exact .inr ⟨_, _, _, rfl, rfl, .run rfl hok.1.2 (hu.imp_right And.left) hk⟩
          · split
            · exact .inr ⟨_, _, _, rfl, rfl, .run rfl hok.2 (hu.imp_right And.right) hk⟩
            · exact .inl ⟨rfl, rfl⟩
        · exact .inl ⟨rfl, rfl⟩
      · exact .inr ⟨_, _, _, rfl, rfl, .same _⟩
      · exact .inl ⟨rfl, rfl⟩
    | case o n₁ n₂ a b =>
      simp only [okC, Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨⟨⟨⟨ho, h1⟩, h2⟩, ha⟩, hb⟩ := hok
      simp only [uni, Bool.and_eq_true] at hu
      have e := inO_eval (xs := xs) (ρ := ρ) o ho
      simp only [inC, stepW, e]
      cases hv : evalW ρ (inO xs ρ.length o) with
      | bad => exact .inl ⟨rfl, rfl⟩
      | ovf => exact .inr ⟨_, _, _, rfl, rfl, .same _⟩
      | ok ws =>
        cases ws with
        | nil => exact .inl ⟨rfl, rfl⟩
        | cons t ws =>
          have hl := evalW_length o _ _ (e.trans hv)
          rw [List.length_cons] at hl
          simp only
          split
          · refine .inr ⟨_, _, _, rfl, rfl, ?_⟩
            rw [← List.append_assoc]
            exact .run (by rw [List.length_append, List.length_take]; omega) ha (hu.imp_right And.left) hk
          · split
            · refine .inr ⟨_, _, _, rfl, rfl, ?_⟩
              rw [← List.append_assoc]
              exact .run (by rw [List.length_append, List.length_take]; omega) hb (hu.imp_right And.right) hk
            · exact .inl ⟨rfl, rfl⟩
    | mop q os c =>
      simp only [okC, Bool.and_eq_true] at hok
      simp only [inC, stepW, inL_eval os hok.1]
      rcases evalWL ρ (os.map (inO xs ρ.length)) with ws | _ | _
      · simp only
        cases decWL q.args ws with
        | none => exact .inl ⟨rfl, rfl⟩
        | some cs =>
          simp only
          cases q.apply cs with
          | none => exact .inr ⟨_, _, _, rfl, rfl, .same _⟩
          | some r => exact .inr ⟨_, _, _, rfl, rfl, .run (ρ := _ :: ρ) rfl hok.2 hu hk⟩
      · exact .inr ⟨_, _, _, rfl, rfl, .same _⟩
      · exact .inl ⟨rfl, rfl⟩

/-- A run from the first of two related states is one from the second, and the other way round. -/
theorem rel_run {n : Nat} {W W₁ : WSt × WMem} (h : WN tbl n W W₁) : ∀ {t : WSt}, Rel xs W.1 t →
    ∃ t₁, WN tbl n (t, W.2) (t₁, W₁.2) ∧ Rel xs W₁.1 t₁ := by
  induction h with
  | refl W => exact fun hr => ⟨_, .refl _, hr⟩
  | step hs _ ih =>
    intro t hr
    rcases rel_step (tbl := tbl) hr _ with ⟨h1, -⟩ | ⟨s', t', m', h1, h2, h3⟩
    · cases h1.symm.trans hs
    · cases h1.symm.trans hs
      obtain ⟨t₁, g1, g2⟩ := ih h3
      exact ⟨t₁, .step h2 g1, g2⟩

theorem rel_run' {n : Nat} {W W₁ : WSt × WMem} (h : WN tbl n W W₁) : ∀ {s : WSt}, Rel xs s W.1 →
    ∃ s₁, WN tbl n (s, W.2) (s₁, W₁.2) ∧ Rel xs s₁ W₁.1 := by
  induction h with
  | refl W => exact fun hr => ⟨_, .refl _, hr⟩
  | step hs _ ih =>
    intro s hr
    rcases rel_step (tbl := tbl) hr _ with ⟨-, h1⟩ | ⟨s', t', m', h1, h2, h3⟩
    · cases h1.symm.trans hs
    · cases h2.symm.trans hs
      obtain ⟨s₁, g1, g2⟩ := ih h3
      exact ⟨s₁, .step h1 g1, g2⟩

/-- The lowering's condition at a state passes to a related one. -/
theorem rel_sem {L : Lay3} {s t : WSt} (h : Rel xs s t) (hs : StepSem L s) : StepSem L t := by
  cases h with
  | same => exact hs
  | @run w d c ρ k k' hd hok hu hk =>
    subst hd
    have cap : ∀ {off : Nat}, off + 2 ≤ ρ.length → CapLive L ρ off → CapLive L (ρ ++ xs) off := fun {off} ho hc => by
      obtain ⟨a, b, h1, h2, h3, h4⟩ := get_front (xs := xs) ho
      simpa only [CapLive, h1, h2, h3, h4] using hc
    cases c with
    | load off i c =>
      simp only [okC, Bool.and_eq_true, decide_eq_true_eq] at hok
      exact cap hok.1.1 hs
    | store off i v c =>
      simp only [okC, Bool.and_eq_true, decide_eq_true_eq] at hok
      exact ⟨cap hok.1.1.1 hs.1, by rw [inO_eval i hok.1.1.2]; exact hs.2⟩
    | app f x =>
      simp only [okC, Bool.and_eq_true] at hok
      show evalW (ρ ++ xs) f ≠ .bad; rw [inO_eval f hok.1]; exact hs
    | mop q os c =>
      simp only [okC, Bool.and_eq_true] at hok
      intro ys cs hy hd
      rw [inL_eval os hok.1] at hy
      exact hs ys cs hy hd
    | _ => trivial

end Brownfield.PA

#print axioms Brownfield.PA.rel_step
#print axioms Brownfield.PA.rel_run'
#print axioms Brownfield.PA.rel_sem
