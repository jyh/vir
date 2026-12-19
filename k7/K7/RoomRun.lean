/-
  O95, STATUS-vir 978 (s4/PREDICTIONS-S4-DEFLATE-ROOM.md, steps 1 to 3): RES excluded for a program whose table is NOT empty. Generic,
  names no program. `S3.res_free` bounds a word run by static measures when the table is empty. Here the same measures bound the run of
  any code that makes no call into the table, for any table (`safe_static`), and a call whose run is closed (no memory operation) is
  bounded by running it (`runC`, `safe_run`). `s3/S3/ResFree.lean` is imported, not edited. A code form that these functions do not name
  (a call, or one that a later compiler adds) counts as a call in `noCall` and gives no answer in `runC`.
-/
import S3.ResFree

namespace K7
open VIRC S3

/-- A run state holds at most E words of ENV, with the growth of its next step, and at most F pending frames. -/
def Within (E F : Nat) : WSt → Prop
  | .run c ρ k => ρ.length + kSize k + grow c ≤ E ∧ k.length ≤ F
  | _ => True

/-- Every state that a word run from W reaches is within the bounds. -/
def Safe (tbl : Table) (E F : Nat) (W : WSt × WMem) : Prop := ∀ n W₁, WN tbl n W W₁ → Within E F W₁.1

variable {tbl : Table} {E F : Nat}

theorem safe_step {W : WSt × WMem} (h : Within E F W.1) (hn : ∀ W', stepW tbl W = some W' → Safe tbl E F W') : Safe tbl E F W := by
  intro n W₁ hr
  cases hr with
  | refl => exact h
  | step hs hr => exact hn _ hs _ _ hr

theorem safe_fault {m : WMem} : Safe tbl E F (.fault, m) := safe_step trivial (fun _ h => by simp [stepW] at h)
theorem safe_ovf {m : WMem} : Safe tbl E F (.ovf, m) := safe_step trivial (fun _ h => by simp [stepW] at h)
theorem safe_done {ws : List W} {m : WMem} : Safe tbl E F (.done ws, m) := safe_step trivial (fun _ h => by simp [stepW] at h)

/-- Room for the bounds leaves no reason for RES. -/
theorem within_noRes {L : Lay3} {st : WSt} (h : Within E F st) (hE : 8 * E ≤ L.env0.toNat - L.envLo.toNat)
    (hS : 16 * (F + 2) + 8 ≤ L.rsp0.toNat + 8 - L.stkLo.toNat) : ¬ ResWhy L st := by
  cases st with
  | run c ρ k =>
    obtain ⟨h1, h2⟩ := h
    simp only [ResWhy, EnvOver, StkOver, List.length_cons]
    omega
  | _ => simp [ResWhy]

/-! ## Code that makes no call into the table -/

def noCall : WCode → Bool
  | .ret _ => true
  | .letE a b => noCall a && noCall b
  | .load _ _ k => noCall k
  | .store _ _ _ k => noCall k
  | .ite _ a b => noCall a && noCall b
  | .case _ _ _ a b => noCall a && noCall b
  | _ => false

/-- Such a code steps as it does with no table. -/
theorem step_noTable {c : WCode} (hc : noCall c = true) (ρ : List W) (k : List (WCode × List W)) (m : WMem) :
    stepW tbl (.run c ρ k, m) = stepW [] (.run c ρ k, m) := by
  cases c <;> first | rfl | simp [noCall] at hc

theorem noCall_step {c c' : WCode} {ρ ρ' : List W} {k k' : List (WCode × List W)} {m m' : WMem} (hc : noCall c = true)
    (hk : ∀ f ∈ k, noCall f.1 = true) (h : stepW tbl (.run c ρ k, m) = some (.run c' ρ' k', m')) :
    noCall c' = true ∧ ∀ f ∈ k', noCall f.1 = true := by
  cases c with
  | ret o =>
    simp only [stepW] at h
    split at h
    · simp at h
    · injrun h
      exact ⟨hk _ (List.mem_cons_self ..), fun f hf => hk f (List.mem_cons_of_mem _ hf)⟩
    · simp at h
    · simp at h
  | letE a b =>
    simp only [noCall, Bool.and_eq_true] at hc
    simp only [stepW] at h
    injrun h
    refine ⟨hc.1, fun f hf => ?_⟩
    rcases List.mem_cons.mp hf with rfl | hf
    · exact hc.2
    · exact hk f hf
  | load off idx kc =>
    simp only [noCall] at hc
    simp only [stepW] at h
    split at h
    · split at h
      · injrun h; exact ⟨hc, hk⟩
      · simp at h
    · simp at h
    · simp at h
  | store off idx v kc =>
    simp only [noCall] at hc
    simp only [stepW] at h
    split at h
    · split at h
      · injrun h; exact ⟨hc, hk⟩
      · simp at h
    · simp at h
    · simp at h
    · simp at h
  | ite o a b =>
    simp only [noCall, Bool.and_eq_true] at hc
    simp only [stepW] at h
    split at h
    · split at h
      · injrun h; exact ⟨hc.1, hk⟩
      · split at h
        · injrun h; exact ⟨hc.2, hk⟩
        · simp at h
    · simp at h
    · simp at h
  | case o n₁ n₂ a b =>
    simp only [noCall, Bool.and_eq_true] at hc
    simp only [stepW] at h
    split at h
    · split at h
      · injrun h; exact ⟨hc.1, hk⟩
      · split at h
        · injrun h; exact ⟨hc.2, hk⟩
        · simp at h
    · simp at h
    · simp at h
  | _ => simp [noCall] at hc

/-- **safe_static.** Where the code and the pending frames make no call into the table, the two measures of `ResFree.lean` bound the run,
    whatever the table is. -/
theorem safe_static : ∀ {c : WCode} {ρ : List W} {k : List (WCode × List W)} {m : WMem}, noCall c = true →
    (∀ f ∈ k, noCall f.1 = true) → topM c ρ.length k ≤ E → topF c k ≤ F → Safe tbl E F (.run c ρ k, m) := by
  suffices H : ∀ n (c : WCode) (ρ : List W) (k : List (WCode × List W)) (m : WMem) W₁, noCall c = true →
      (∀ f ∈ k, noCall f.1 = true) → topM c ρ.length k ≤ E → topF c k ≤ F → WN tbl n (.run c ρ k, m) W₁ → Within E F W₁.1 by
    intro c ρ k m h1 h2 h3 h4 n W₁ hr
    exact H n c ρ k m W₁ h1 h2 h3 h4 hr
  intro n
  induction n with
  | zero =>
    intro c ρ k m W₁ _ _ hE hF hr
    cases hr
    obtain ⟨h1, h2⟩ := size_le_top c ρ k
    exact ⟨by omega, by omega⟩
  | succ n ih =>
    intro c ρ k m W₁ hc hk hE hF hr
    cases hr with
    | step hs hr =>
      rename_i Wb
      obtain ⟨st, mb⟩ := Wb
      cases st with
      | run cb ρb kb =>
        obtain ⟨g1, g2⟩ := noCall_step hc hk hs
        rw [step_noTable hc] at hs
        obtain ⟨a1, a2⟩ := top_step hs
        exact ih _ _ _ _ _ g1 g2 (by omega) (by omega) hr
      | done ws => exact safe_done (E := E) (F := F) _ _ hr
      | fault => exact safe_fault (E := E) (F := F) _ _ hr
      | ovf => exact safe_ovf (E := E) (F := F) _ _ hr

/-! ## One step at a time -/

section
variable {ρ : List W} {k : List (WCode × List W)} {m : WMem}

theorem safe_load {off : Nat} {idx : WOpd} {c : WCode} {a len i : W} (h1 : ρ[off]? = some a) (h2 : ρ[off + 1]? = some len)
    (h3 : evalW ρ idx = .ok [i]) (hw : ρ.length + kSize k + 1 ≤ E ∧ k.length ≤ F)
    (hn : Safe tbl E F (.run c (m (cellAddr a i) :: ρ) k, m)) : Safe tbl E F (.run (.load off idx c) ρ k, m) := by
  refine safe_step hw (fun W' hs => ?_)
  simp only [stepW, h1, h2, h3] at hs
  split_ifs at hs <;> (cases hs; first | exact hn | exact safe_fault)

theorem safe_ite {o : WOpd} {c₁ c₂ : WCode} {b : Bool} (h : evalW ρ o = .ok [boolW b]) (hw : ρ.length + kSize k ≤ E ∧ k.length ≤ F)
    (h1 : b = true → Safe tbl E F (.run c₁ ρ k, m)) (h2 : b = false → Safe tbl E F (.run c₂ ρ k, m)) :
    Safe tbl E F (.run (.ite o c₁ c₂) ρ k, m) := by
  refine safe_step hw (fun W' hs => ?_)
  simp only [stepW, h] at hs
  cases b with
  | true => simp only [boolW, if_true] at hs; cases hs; exact h1 rfl
  | false =>
    rw [show boolW false = 0 from rfl, if_neg (by decide), if_pos rfl] at hs
    cases hs; exact h2 rfl

theorem safe_letE {c₁ c₂ : WCode} (hw : ρ.length + kSize k ≤ E ∧ k.length ≤ F) (hn : Safe tbl E F (.run c₁ ρ ((c₂, ρ) :: k), m)) :
    Safe tbl E F (.run (.letE c₁ c₂) ρ k, m) := by
  refine safe_step hw (fun W' hs => ?_)
  simp only [stepW] at hs
  cases hs; exact hn

theorem safe_app {f x : WOpd} {l : W} {ws : List W} {b : WCode} (h1 : evalW ρ f = .ok [l]) (h2 : evalW ρ x = .ok ws)
    (h3 : tbl[l.toNat]? = some (true, b)) (hw : ρ.length + kSize k + (wid x + 1) ≤ E ∧ k.length ≤ F)
    (hn : Safe tbl E F (.run b (ws ++ [l]) k, m)) : Safe tbl E F (.run (.app f x) ρ k, m) := by
  refine safe_step hw (fun W' hs => ?_)
  simp only [stepW, h1, h2, h3] at hs
  cases hs; exact hn

end

/-! ## A closed call, run -/

/-- Run a code that makes no memory operation, with fuel. The answer is the returned words, if every state on the way is within the
    bounds. A memory operation, an overflow, a bad shape or the end of the fuel gives no answer. -/
def runC (tbl : Table) (E F : Nat) : Nat → WCode → List W → List (WCode × List W) → Option (List W)
  | 0, _, _, _ => none
  | n + 1, c, ρ, k =>
    if ρ.length + kSize k + grow c ≤ E ∧ k.length ≤ F then
      match c with
      | .ret o => match evalW ρ o, k with
        | .ok ws, [] => some ws
        | .ok ws, (c', ρ') :: k' => runC tbl E F n c' (ws ++ ρ') k'
        | _, _ => none
      | .letE a b => runC tbl E F n a ρ ((b, ρ) :: k)
      | .app f x => match evalW ρ f, evalW ρ x with
        | .ok [l], .ok ws => match tbl[l.toNat]? with
          | some (false, b) => runC tbl E F n b ws k
          | some (true, b) => runC tbl E F n b (ws ++ [l]) k
          | none => none
        | _, _ => none
      | .ite o a b => match evalW ρ o with
        | .ok [x] => if x = 1 then runC tbl E F n a ρ k else if x = 0 then runC tbl E F n b ρ k else none
        | _ => none
      | _ => none
    else none

theorem kSize_append : ∀ (k K : List (WCode × List W)), kSize (k ++ K) = kSize k + kSize K
  | [], K => by simp [kSize]
  | (_, ρ) :: k, K => by simp only [List.cons_append, kSize, kSize_append k K]; omega

/-- **safe_run.** If `runC` answers, the same run above the frame (c₂, ρ₂) and any frames K is safe, if what follows its return is. -/
theorem safe_run {E' F' : Nat} {c₂ : WCode} {ρ₂ : List W} {K : List (WCode × List W)} (hE : E + (ρ₂.length + kSize K) ≤ E')
    (hF : F + (K.length + 1) ≤ F') : ∀ (n : Nat) (c : WCode) (ρ : List W) (k : List (WCode × List W)) (ws : List W),
      runC tbl E F n c ρ k = some ws → ∀ (m : WMem), Safe tbl E' F' (.run c₂ (ws ++ ρ₂) K, m) →
        Safe tbl E' F' (.run c ρ (k ++ (c₂, ρ₂) :: K), m) := by
  intro n
  induction n with
  | zero => intro c ρ k ws h; simp [runC] at h
  | succ n ih =>
    intro c ρ k ws h m hn
    unfold runC at h
    split at h
    · rename_i hb
      have hw : Within E' F' (.run c ρ (k ++ (c₂, ρ₂) :: K)) := by
        refine ⟨?_, ?_⟩
        · rw [kSize_append]; simp only [kSize]; omega
        · simp only [List.length_append, List.length_cons]; omega
      refine safe_step hw (fun W' hs => ?_)
      cases c with
      | ret o =>
        simp only at h
        split at h
        · rename_i ws' he
          simp only [Option.some.injEq] at h
          subst h
          simp only [stepW, he, List.nil_append] at hs
          cases hs; exact hn
        · rename_i ws' c' ρ' k' he
          simp only [stepW, he, List.cons_append] at hs
          cases hs; exact ih _ _ _ _ h _ hn
        · simp at h
      | letE a b =>
        simp only at h
        simp only [stepW] at hs
        cases hs
        exact ih a ρ ((b, ρ) :: k) ws h _ hn
      | app f x =>
        simp only at h
        split at h
        · rename_i l ws' h1 h2
          split at h
          · rename_i b h3
            simp only [stepW, h1, h2, h3] at hs
            cases hs; exact ih _ _ _ _ h _ hn
          · rename_i b h3
            simp only [stepW, h1, h2, h3] at hs
            cases hs; exact ih _ _ _ _ h _ hn
          · simp at h
        · simp at h
      | ite o a b =>
        simp only at h
        split at h
        · rename_i x h1
          simp only [stepW, h1] at hs
          split_ifs at h hs with hx hy
          · cases hs; exact ih _ _ _ _ h _ hn
          · cases hs; exact ih _ _ _ _ h _ hn
        · simp at h
      | _ => simp at h
    · simp at h

end K7

#print axioms K7.safe_static
#print axioms K7.safe_run
