/-
  STATUS-vir row 994 (PREDICTIONS-FIELD-READS): A COMPILED PROGRAM WITHOUT THE COPIES OF ITS FIELD READS. GENERIC: names no program.
  The compiler reads a field of the dispatcher's argument by a chain of `take` and `drop`, and the lowering copies a whole operand before it takes or
  drops a part of it. `optC` is a pass on the word program: `take n` and `drop n` of a slice of the environment become the smaller slice.
  - `optO_eval`: where the old operand is not stuck, the new one has the same outcome;
  - `opt_run`: a run of the old program that does not end in OVF is, state by state, a run of the new one (`img`), as many word steps long;
  - `opt_reach`: if the old run ends, every state that the new program reaches is the image of a state of that run;
  - `s3_refines_opt`: so the conditions of the lowering hold for the new program because they held for the old one, and the machine matches the new run.
  The pass is not in the compiler. Nothing proved is edited.
-/
import Brownfield.StepsRun

namespace Brownfield.FR
open VIRC S3 X86 K7 Brownfield.NS

/-! ## The pass -/

def mkTake (n : Nat) : WOpd → WOpd
  | .slice off len => .slice off (min n len)
  | a => .take n a

def mkDrop (n : Nat) : WOpd → WOpd
  | .slice off len => .slice (off + min n len) (len - n)
  | a => .drop n a

def optO : WOpd → WOpd
  | .take n a => mkTake n (optO a)
  | .drop n a => mkDrop n (optO a)
  | .arith op a b => .arith op (optO a) (optO b)
  | .bnot a => .bnot (optO a)
  | .cat a b => .cat (optO a) (optO b)
  | .tag t pad a => .tag t pad (optO a)
  | .slice off len => .slice off len
  | .imm ws => .imm ws

def optC : WCode → WCode
  | .ret o => .ret (optO o)
  | .letE c₁ c₂ => .letE (optC c₁) (optC c₂)
  | .load off i c => .load off (optO i) (optC c)
  | .store off i v c => .store off (optO i) (optO v) (optC c)
  | .app f x => .app (optO f) (optO x)
  | .ite o c₁ c₂ => .ite (optO o) (optC c₁) (optC c₂)
  | .case o n₁ n₂ c₁ c₂ => .case (optO o) n₁ n₂ (optC c₁) (optC c₂)
  | .mop q os c => .mop q (os.map optO) (optC c)

def optT (tbl : Table) : Table := tbl.map fun e => (e.1, optC e.2)

/-! ## Operands -/

theorem bind_ne {r : WRes} {f : List W → WRes} (h : r.bind f ≠ .bad) : r ≠ .bad := by rintro rfl; exact h rfl

theorem mkTake_eval {ρ : List W} {n : Nat} : ∀ {a : WOpd}, evalW ρ a ≠ .bad → evalW ρ (mkTake n a) = evalW ρ (.take n a)
  | .slice off len, h => by
    simp only [evalW] at h
    split at h
    · rename_i hl
      simp only [mkTake, evalW, if_pos hl, if_pos (show off + min n len ≤ ρ.length by omega), WRes.bind, List.take_take]
    · exact absurd rfl h
  | .imm _, _ | .arith _ _ _, _ | .bnot _, _ | .cat _ _, _ | .take _ _, _ | .drop _ _, _ | .tag _ _ _, _ => rfl

theorem mkDrop_eval {ρ : List W} {n : Nat} : ∀ {a : WOpd}, evalW ρ a ≠ .bad → evalW ρ (mkDrop n a) = evalW ρ (.drop n a)
  | .slice off len, h => by
    simp only [evalW] at h
    split at h
    · rename_i hl
      simp only [mkDrop, evalW, if_pos hl, if_pos (show off + min n len + (len - n) ≤ ρ.length by omega), WRes.bind, WRes.ok.injEq]
      rcases Nat.le_total n len with hn | hn
      · rw [Nat.min_eq_left hn, List.drop_take, List.drop_drop]
      · rw [Nat.sub_eq_zero_of_le hn, List.take_zero, List.drop_eq_nil_of_le]
        exact le_trans (List.length_take_le _ _) hn
    · exact absurd rfl h
  | .imm _, _ | .arith _ _ _, _ | .bnot _, _ | .cat _ _, _ | .take _ _, _ | .drop _ _, _ | .tag _ _ _, _ => rfl

/-- **optO_eval.** Where the old operand is not stuck, the new one has the same outcome. -/
theorem optO_eval {ρ : List W} : ∀ (o : WOpd), evalW ρ o ≠ .bad → evalW ρ (optO o) = evalW ρ o
  | .slice _ _, _ => rfl
  | .imm _, _ => rfl
  | .take n a, h => by
    have ha : evalW ρ a ≠ .bad := bind_ne (by simpa only [evalW] using h)
    have e := optO_eval a ha
    rw [optO, mkTake_eval (by rw [e]; exact ha)]; simp only [evalW, e]
  | .drop n a, h => by
    have ha : evalW ρ a ≠ .bad := bind_ne (by simpa only [evalW] using h)
    have e := optO_eval a ha
    rw [optO, mkDrop_eval (by rw [e]; exact ha)]; simp only [evalW, e]
  | .bnot a, h => by
    have ha : evalW ρ a ≠ .bad := bind_ne (by simpa only [evalW] using h)
    simp only [optO, evalW, optO_eval a ha]
  | .tag t pad a, h => by
    have ha : evalW ρ a ≠ .bad := bind_ne (by simpa only [evalW] using h)
    simp only [optO, evalW, optO_eval a ha]
  | .arith op a b, h => by
    have ha : evalW ρ a ≠ .bad := bind_ne (by simpa only [evalW] using h)
    simp only [optO, evalW, optO_eval a ha]
    simp only [evalW] at h
    cases e : evalW ρ a with
    | ok xs =>
      simp only [e, WRes.bind] at h ⊢
      rw [optO_eval b (fun h0 => h (by rw [h0]))]
    | _ => rfl
  | .cat a b, h => by
    have ha : evalW ρ a ≠ .bad := bind_ne (by simpa only [evalW] using h)
    simp only [optO, evalW, optO_eval a ha]
    simp only [evalW] at h
    cases e : evalW ρ a with
    | ok xs =>
      simp only [e, WRes.bind] at h ⊢
      rw [optO_eval b (bind_ne (f := fun ys => .ok (xs ++ ys)) h)]
    | _ => rfl

theorem optL_eval {ρ : List W} : ∀ (os : List WOpd), evalWL ρ os ≠ .bad → evalWL ρ (os.map optO) = evalWL ρ os
  | [], _ => rfl
  | o :: os, h => by
    have ha : evalW ρ o ≠ .bad := bind_ne (by simpa only [evalWL] using h)
    simp only [List.map_cons, evalWL, optO_eval o ha]
    simp only [evalWL] at h
    cases e : evalW ρ o with
    | ok xs =>
      simp only [e, WRes.bind] at h ⊢
      rw [optL_eval os (bind_ne (f := fun ys => .ok (xs ++ ys)) h)]
    | _ => rfl

/-! ## Runs -/

/-- The new program's state for a state of the old one. -/
def img : WSt × WMem → WSt × WMem
  | (.run c ρ k, m) => (.run (optC c) ρ (k.map fun e => (optC e.1, e.2)), m)
  | W => W

variable {tbl : Table}

/-- A step of the old program that does not overflow is a step of the new one. -/
theorem opt_step {W W' : WSt × WMem} (h : stepW tbl W = some W') (hv : W'.1 ≠ .ovf) : stepW (optT tbl) (img W) = some (img W') := by
  obtain ⟨w, m⟩ := W
  cases w with
  | done _ => simp [stepW] at h
  | fault => simp [stepW] at h
  | ovf => simp [stepW] at h
  | run c ρ k =>
    cases c with
    | ret o =>
      simp only [stepW] at h
      cases he : evalW ρ o with
      | bad => simp [he] at h
      | ovf => simp only [he, Option.some.injEq] at h; subst h; exact absurd rfl hv
      | ok ws =>
        have e := (optO_eval o (by rw [he]; simp)).trans he
        cases k with
        | nil => simp only [he, Option.some.injEq] at h; subst h; simp only [img, optC, stepW, e, List.map_nil]
        | cons f k => simp only [he, Option.some.injEq] at h; subst h; simp only [img, optC, stepW, e, List.map_cons]
    | letE c₁ c₂ =>
      simp only [stepW, Option.some.injEq] at h; subst h
      simp only [img, optC, stepW, List.map_cons]
    | load off i c =>
      simp only [stepW] at h
      split at h
      · rename_i b l j hb hl he
        have e := (optO_eval i (by rw [he]; simp)).trans he
        split at h <;> (simp only [Option.some.injEq] at h; subst h; simp only [img, optC, stepW, hb, hl, e]; simp_all)
      · simp only [Option.some.injEq] at h; subst h; exact absurd rfl hv
      · cases h
    | store off i v c =>
      simp only [stepW] at h
      split at h
      · rename_i b l j y hb hl he hy
        have e := (optO_eval i (by rw [he]; simp)).trans he
        have e' := (optO_eval v (by rw [hy]; simp)).trans hy
        split at h <;> (simp only [Option.some.injEq] at h; subst h; simp only [img, optC, stepW, hb, hl, e, e']; simp_all)
      · simp only [Option.some.injEq] at h; subst h; exact absurd rfl hv
      · simp only [Option.some.injEq] at h; subst h; exact absurd rfl hv
      · cases h
    | app f x =>
      simp only [stepW] at h
      split at h
      · rename_i l ws he hy
        have e := (optO_eval f (by rw [he]; simp)).trans he
        have e' := (optO_eval x (by rw [hy]; simp)).trans hy
        split at h
        · rename_i b ht
          simp only [Option.some.injEq] at h; subst h
          simp only [img, optC, stepW, e, e', optT, List.getElem?_map, ht, Option.map_some]
        · rename_i b ht
          simp only [Option.some.injEq] at h; subst h
          simp only [img, optC, stepW, e, e', optT, List.getElem?_map, ht, Option.map_some]
        · cases h
      · simp only [Option.some.injEq] at h; subst h; exact absurd rfl hv
      · simp only [Option.some.injEq] at h; subst h; exact absurd rfl hv
      · cases h
    | ite o c₁ c₂ =>
      simp only [stepW] at h
      split at h
      · rename_i b he
        have e := (optO_eval o (by rw [he]; simp)).trans he
        split at h
        · rename_i hb; simp only [Option.some.injEq] at h; subst h; simp only [img, optC, stepW, e, if_pos hb]
        · rename_i hb
          split at h
          · rename_i hb0; simp only [Option.some.injEq] at h; subst h; simp only [img, optC, stepW, e, if_neg hb, if_pos hb0]
          · cases h
      · simp only [Option.some.injEq] at h; subst h; exact absurd rfl hv
      · cases h
    | case o n₁ n₂ c₁ c₂ =>
      simp only [stepW] at h
      split at h
      · rename_i t ws he
        have e := (optO_eval o (by rw [he]; simp)).trans he
        split at h
        · rename_i hb; simp only [Option.some.injEq] at h; subst h; simp only [img, optC, stepW, e, if_pos hb]
        · rename_i hb
          split at h
          · rename_i hb0; simp only [Option.some.injEq] at h; subst h; simp only [img, optC, stepW, e, if_neg hb, if_pos hb0]
          · cases h
      · simp only [Option.some.injEq] at h; subst h; exact absurd rfl hv
      · cases h
    | mop q os c =>
      simp only [stepW] at h
      cases he : evalWL ρ os with
      | bad => simp [he] at h
      | ovf => simp only [he, Option.some.injEq] at h; subst h; exact absurd rfl hv
      | ok xs =>
        have e := (optL_eval os (by rw [he]; simp)).trans he
        simp only [he] at h
        cases hd : decWL q.args xs with
        | none => simp [hd] at h
        | some cs =>
          simp only [hd] at h
          cases ha : q.apply cs <;> (simp only [ha, Option.some.injEq] at h; subst h; simp only [img, optC, stepW, e, hd, ha])

/-- **opt_run.** A run of the old program that does not end in OVF is a run of the new one. -/
theorem opt_run {k : Nat} {W Wf : WSt × WMem} (h : WN tbl k W Wf) (hv : Wf.1 ≠ .ovf) : WN (optT tbl) k (img W) (img Wf) := by
  induction h with
  | refl => exact .refl _
  | step hs hr ih =>
    rename_i n s s' s''
    refine .step (opt_step hs fun h0 => ?_) (ih hv)
    obtain ⟨w, m⟩ := s'
    simp only at h0; subst h0
    cases hr with
    | refl => exact hv rfl
    | step hs' _ => simp [stepW] at hs'

/-- **opt_reach.** If the old run from W ends in `done`, every state that the new program reaches from W's image is the image of a state of the old
    run, which is `done` or has a next step. -/
theorem opt_reach {k : Nat} {W Wf : WSt × WMem} (h : WN tbl k W Wf) (hd : ∃ ws, Wf.1 = .done ws) :
    ∀ {j : Nat} {W₁ : WSt × WMem}, WN (optT tbl) j (img W) W₁ →
      ∃ W₂, WN tbl j W W₂ ∧ W₁ = img W₂ ∧ ((∃ ws, W₂.1 = .done ws) ∨ ∃ W₃, stepW tbl W₂ = some W₃) := by
  induction h with
  | refl W =>
    intro j W₁ hr
    obtain ⟨ws, hw⟩ := hd
    obtain ⟨w, m⟩ := W
    simp only at hw; subst hw
    cases hr with
    | refl => exact ⟨_, .refl _, rfl, .inl ⟨ws, rfl⟩⟩
    | step hs _ => simp [img, stepW] at hs
  | step hs hr ih =>
    rename_i n s s' s''
    intro j W₁ hj
    cases hj with
    | refl => exact ⟨s, .refl _, rfl, .inr ⟨_, hs⟩⟩
    | step hs₁ hj =>
      have hv : s'.1 ≠ .ovf := by
        intro h0
        obtain ⟨w, m⟩ := s'
        simp only at h0; subst h0
        cases hr with
        | refl => obtain ⟨ws, hw⟩ := hd; cases hw
        | step hs' _ => simp [stepW] at hs'
      rw [opt_step hs hv, Option.some.injEq] at hs₁
      subst hs₁
      obtain ⟨W₂, g1, g2, g3⟩ := ih hd hj
      exact ⟨W₂, .step hs g1, g2, g3⟩

/-- The lowering's condition at a state passes to its image. -/
theorem opt_sem {L : Lay3} {W₂ : WSt × WMem} (h : StepSem L W₂.1) (hs : (∃ ws, W₂.1 = .done ws) ∨ ∃ W₃, stepW tbl W₂ = some W₃) :
    StepSem L (img W₂).1 := by
  obtain ⟨w, m⟩ := W₂
  cases w with
  | run c ρ k =>
    cases c with
    | load off i c => exact h
    | store off i v c => exact ⟨h.1, by rw [optO_eval i h.2]; exact h.2⟩
    | app f x => show evalW ρ (optO f) ≠ .bad; rw [optO_eval f h]; exact h
    | mop q os c =>
      rcases hs with ⟨ws, hw⟩ | ⟨W₃, hs⟩
      · cases hw
      · intro xs cs hx hd
        have hb : evalWL ρ os ≠ .bad := by
          intro h0; simp [stepW, h0] at hs
        rw [optL_eval os hb] at hx
        exact h xs cs hx hd
    | _ => trivial
  | _ => trivial

/-! ## The machine -/

/-- **s3_refines_opt.** The lowering of the NEW program, from the old program's finished run: the machine matches the new word run of price t in at most
    t + 3 steps, or some state that the new program reaches has a reason for RES. The premises are `s3_refines_n`'s, with the new program's code, its
    demand on BUF and its size; the source relation and the absence of faults are the old program's. -/
theorem s3_refines_opt {ilen : X86.Op → Nat} {main : WCode} {base : W} {C : Ctx3} {p : Program} {L : Lay3}
    {lay : Int → W} {τfin : VIRL2.Ty₂} {I₀ : St × VIRL2.Store}
    (hCdef : C = ctxOfU ilen (optT tbl) (optC main) base) (hp : p = lower3u ilen (optT tbl) (optC main) base) (hC : ∀ o, 1 ≤ ilen o)
    (hb : bytes C (allCode C (optT tbl) (optC main)) < 2 ^ 64) (hT64 : tbl.length < 2 ^ 64)
    (hNm : needW (optC main) ≤ L.bufN) (hNt : ∀ e ∈ optT tbl, needW e.2 ≤ L.bufN)
    (hL : L.Ok) (hcanon : ∀ a i, p.at? a = some i → canonical a = true) (hretc : canonical L.ret0 = true)
    (hstub : L.stubRet = base + BitVec.ofNat 64 (bytes C (stubHead C)))
    {ρ₀ : List W} {wm : WMem} {s : Cpu} (hD : DriverCall L ρ₀ wm s) (hrip : s.rip = base)
    (h0 : VIRC.B.SRel tbl lay τfin I₀ (.run main ρ₀ [], wm)) (hlive : ∀ a, VIRBridge.Live I₀.2 lay a → L.live a)
    (hnf : ∀ k W₁, WN tbl k (.run main ρ₀ [], wm) W₁ → W₁.1 ≠ .fault)
    {n : Nat} {ws : List W} {m' : WMem} (hold : WN tbl n (.run main ρ₀ [], wm) (.done ws, m'))
    {t : Nat} {Wf : WSt × WMem} (hrun : WC (optT tbl) t (.run (optC main) ρ₀ [], wm) Wf) :
    (∃ m, m ≤ t + 3 ∧ R3 C p L Wf (runP p m s)) ∨ ∃ k Wr, WN (optT tbl) k (.run (optC main) ρ₀ [], wm) Wr ∧ ResWhy L Wr.1 := by
  have hT64' : (optT tbl).length < 2 ^ 64 := by simpa [optT] using hT64
  obtain ⟨hst, hF, hO, hR, hM, hTb⟩ := lower3_placed (bc := false) hCdef hp hC hb
  have E : StepEnv C p L := ⟨hL, hcanon, hretc, hF, hO, hR⟩
  have hC' : ∀ o, 1 ≤ C.ilen o := by subst hCdef; exact hC
  have hT : TblOk C p (optT tbl) := ⟨by subst hCdef; rfl, by subst hCdef; exact hT64', hTb⟩
  have hE : Entry C p L (optC main) ρ₀ wm s := ⟨hD.stopped, by rw [hrip]; exact hst, by rw [hrip]; exact hstub, hM, hD.r14, hD.rbx,
    hD.r12, hD.rsp, hD.ret, hD.cb16, hD.cb24, hD.rep, hD.words, hD.hi, hD.stk⟩
  obtain ⟨f1, f2⟩ := fits_all (N := bytes C (allCode C (optT tbl) (optC main))) (le_refl _)
  have hreach : ∀ k W₁, WN (optT tbl) k (.run (optC main) ρ₀ [], wm) W₁ → ∃ W₂, WN tbl k (.run main ρ₀ [], wm) W₂ ∧ W₁ = img W₂ ∧
      ((∃ ws, W₂.1 = .done ws) ∨ ∃ W₃, stepW tbl W₂ = some W₃) := fun k W₁ hk => opt_reach hold ⟨ws, rfl⟩ hk
  have hsem : ∀ k W₁, WN (optT tbl) k (.run (optC main) ρ₀ [], wm) W₁ → StepSem L W₁.1 := by
    intro k W₁ hk
    obtain ⟨W₂, g1, rfl, g3⟩ := hreach k W₁ hk
    refine opt_sem ?_ g3
    rcases S3.B.srel_reach_R hT64 g1 h0 with ⟨I₁, h1, h2⟩ | ht
    · exact S3.B.stepSem_of_srel hT64 h1 (fun a ha => hlive a (live_of_R h2 a ha))
    · obtain ⟨w, m⟩ := W₂
      rcases ht with ht | ht <;> (simp only at ht; subst ht; trivial)
  have hnf' : ∀ k W₁, WN (optT tbl) k (.run (optC main) ρ₀ [], wm) W₁ → W₁.1 ≠ .fault := by
    intro k W₁ hk
    obtain ⟨⟨w, m⟩, g1, rfl, -⟩ := hreach k W₁ hk
    have := hnf k _ g1
    cases w <;> simp_all [img]
  rcases s3_run_n E hC' hT hb hrun (runP p 3 s) (entry_r3 E hE)
      (fun k W₁ hk => stepOk_of (needOk_run hNt hk ⟨hNm, by simp⟩) (hsem k W₁ hk))
      (fun k W₁ hk => fits_run f2 hk ⟨f1, by simp⟩) (fun _ => hnf') with ⟨m, hm, h⟩ | h
  · exact Or.inl ⟨3 + m, by omega, by rw [runP_add]; exact h⟩
  · exact Or.inr h

end Brownfield.FR

#print axioms Brownfield.FR.optO_eval
#print axioms Brownfield.FR.opt_run
#print axioms Brownfield.FR.s3_refines_opt
