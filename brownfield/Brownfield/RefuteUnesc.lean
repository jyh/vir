/-
  STATUS-vir row 543 stage 3 (PREDICTIONS-SUDO-TRIPLE-3): the reds in the term, by TLRefute's route. For T's `--movechk` terms
  of p1 (sudo 1.9.5p1's loop, narrowed), m1 (the fix without `from[1] != '\0'`) and m2 (the fix without its room checks), one
  concrete two-region store meets the precondition, and the term's S1 run from it STICKS (kernel evaluation, fuel 400). A triple
  would give, through `s1_nostick`, that no such run sticks outside `done`; so no triple holds, whatever the postcondition.
  The store is built from the empty store by L2's own operations: alloc Lf (from, at cap 0), alloc Lu (user_args, at cap Lf),
  then from's bytes written in order by `store`. Each step's assertion comes from L2's op triples (`alloc_axiom`, `store_at`,
  `op_frame`), so the precondition and well-formedness are DERIVED, never asserted. The bytes are generated from main_sudo.c
  (SudoWit.lean). Controls (SR2): p2's term finishes on W0–W3 from the same stores.
-/
import Brownfield.Refute
import Brownfield.GreenUnesc2
import Brownfield.TL_unesc_mc
import Brownfield.TL_unesc_m1_mc
import Brownfield.SudoWit

namespace Brownfield.SR
open VIRC VIRL1 VIRL2
open Brownfield.SU (PostU)
open Brownfield.SM (eUnescM2)

/-! ## The witness store, built by L2's operations -/

/-- The store an operation leaves (σ itself if it faults). -/
def nxt (o : Op) (vs : List Atom₂) (σ : Store) : Store :=
  match opStep o vs σ with
  | some (_, σ') => σ'
  | none => σ

/-- An op triple used on a WHOLE store, with the empty frame: the step exists, lands on `nxt`, and keeps WF. -/
theorem op_run {A : Assn} {o : Op} {vs : List Atom₂} {Q : Atom₂ → Assn} (h : OpTriple A o vs Q) {σ : Store} (hA : A σ)
    (hwf : Store.WF σ) : ∃ v, opStep o vs σ = some (v, nxt o vs σ) ∧ Q v (nxt o vs σ) ∧ Store.WF (nxt o vs σ) := by
  obtain ⟨v, σq, hop, -, hwf', hQ⟩ :=
    h σ Store.empty hA (disj_symm (disj_empty_left σ)) (by rwa [store_empty_union_right])
  simp only [store_empty_union_right] at hop hwf'
  have hn : nxt o vs σ = σq := by simp [nxt, hop]
  rw [hn]
  exact ⟨v, hop, hQ, hwf'⟩

/-- from's cells, indexed from n. -/
def idx : Nat → List Int → List (Int × Int)
  | _, [] => []
  | n, b :: bs => ((n : Int), b) :: idx (n + 1) bs

/-- Each (i, v) written into from's region (cap 0), in order. -/
def wr : List (Int × Int) → Store → Store
  | [], σ => σ
  | (i, v) :: ws, σ => wr ws (nxt .store [.const (.cap 0), .const (.int i), .const (.int v)] σ)

/-- from's contents after those writes, as `store_at` states them. -/
def upd (f : Int → Int) : List (Int × Int) → Int → Int
  | [] => f
  | (i, v) :: ws => upd (Function.update f (0 + i) v) ws

theorem wr_spec (Lf : Nat) (R : Assn) : ∀ (ws : List (Int × Int)) (f : Int → Int) (σ : Store),
    (∀ iv ∈ ws, 0 ≤ iv.1 ∧ iv.1 < (Lf : Int)) → (RegionAt 0 Lf f ∗ R) σ → Store.WF σ →
    (RegionAt 0 Lf (upd f ws) ∗ R) (wr ws σ) ∧ Store.WF (wr ws σ)
  | [], _, _, _, h, hwf => ⟨h, hwf⟩
  | (i, v) :: ws, f, σ, hb, h, hwf => by
    obtain ⟨c, -, hQ, hwf'⟩ := op_run (op_frame R (store_at 0 Lf f i v (hb (i, v) (by simp)))) h hwf
    exact wr_spec Lf R ws _ _ (fun iv hm => hb iv (by simp [hm])) (sep_pure_left hQ).2 hwf'

/-- The witness store: alloc |bs| (from, at cap 0), alloc Lu (user_args, next), then bs written into from in order. -/
def wst (bs : List Int) (Lu : Nat) : Store :=
  wr (idx 0 bs) (nxt .alloc [.const (.int Lu)] (nxt .alloc [.const (.int bs.length)] Store.empty))

/-- The precondition at `wst`, from L2's op triples. The two bases are read off `opStep` (h1, h2), never assumed. -/
theorem wst_pre (bs : List Int) (Lu : Nat) (hLf : 0 < bs.length) (hLu : 0 < Lu)
    (h1 : (opStep .alloc [.const (.int bs.length)] Store.empty).map Prod.fst = some (.const (.cap 0)))
    (h2 : (opStep .alloc [.const (.int Lu)] (nxt .alloc [.const (.int bs.length)] Store.empty)).map Prod.fst =
      some (.const (.cap bs.length)))
    (hb : ∀ iv ∈ idx 0 bs, 0 ≤ iv.1 ∧ iv.1 < (bs.length : Int)) :
    (RegionAt 0 bs.length (upd (fun _ => 0) (idx 0 bs)) ∗ RegionAt bs.length Lu (fun _ => 0)) (wst bs Lu) ∧
      Store.WF (wst bs Lu) := by
  obtain ⟨v1, hop1, ⟨p1, hv1, hr1⟩, hwf1⟩ :=
    op_run (alloc_axiom (bs.length : Int) (by omega)) (σ := Store.empty) rfl wf_empty
  have e1 : v1 = .const (.cap 0) := by simpa [hop1] using h1
  rw [e1] at hv1
  cases hv1
  have hr1' : RegionAt 0 bs.length (fun _ => 0) (nxt .alloc [.const (.int bs.length)] Store.empty) := hr1
  obtain ⟨v2, hop2, hQ2, hwf2⟩ :=
    op_run (op_frame (RegionAt 0 bs.length (fun _ => 0)) (alloc_axiom (Lu : Int) (by omega))) (emp_sep hr1') hwf1
  obtain ⟨p2, hv2, h2'⟩ := sep_ex_pure_left hQ2
  have e2 : v2 = .const (.cap bs.length) := by simpa [hop2] using h2
  rw [e2] at hv2
  cases hv2
  exact wr_spec bs.length _ (idx 0 bs) _ _ hb (sep_comm h2') hwf2

/-! ## from's contents as the witness's bytes -/

/-- Cell a of from holds bs[a] (only 0 ≤ a < |bs| is ever read: `RegionAt` sees f on its region only). -/
def byteF (bs : List Int) (a : Int) : Int := bs.getD a.toNat 0

theorem regionAt_congr {p : Int} {n : Nat} {f g : Int → Int} {σ : Store} (h : ∀ a, Store.InRegion a p n → f a = g a)
    (hr : RegionAt p n f σ) : RegionAt p n g σ := by
  refine ⟨hr.1, fun a => ?_⟩
  rw [hr.2 a]
  split_ifs with hc
  · rw [h a hc]
  · rfl

theorem sep_congr_left {P P' R : Assn} {σ : Store} (h : ∀ σ, P σ → P' σ) (hs : (P ∗ R) σ) : (P' ∗ R) σ := by
  obtain ⟨σ₁, σ₂, hd, he, h1, h2⟩ := hs
  exact ⟨σ₁, σ₂, hd, he, h σ₁ h1, h2⟩

/-- The writes leave exactly the bytes, from a finite check over the region's indices (by `decide` per witness). -/
theorem agree_of_check (bs : List Int) (hc : ∀ i < bs.length, upd (fun _ => 0) (idx 0 bs) (i : Int) = byteF bs i) :
    ∀ a, Store.InRegion a 0 bs.length → upd (fun _ => 0) (idx 0 bs) a = byteF bs a := by
  intro a ⟨h0, h1⟩
  have := hc a.toNat (by omega)
  rwa [Int.toNat_of_nonneg h0] at this

/-- The precondition at the witness store, with from holding exactly the witness's bytes. -/
theorem pre_of (bs : List Int) (Lu : Nat) (hLf : 0 < bs.length) (hLu : 0 < Lu)
    (h1 : (opStep .alloc [.const (.int bs.length)] Store.empty).map Prod.fst = some (.const (.cap 0)))
    (h2 : (opStep .alloc [.const (.int Lu)] (nxt .alloc [.const (.int bs.length)] Store.empty)).map Prod.fst =
      some (.const (.cap bs.length)))
    (hb : ∀ iv ∈ idx 0 bs, 0 ≤ iv.1 ∧ iv.1 < (bs.length : Int))
    (hc : ∀ i < bs.length, upd (fun _ => 0) (idx 0 bs) (i : Int) = byteF bs i) :
    (RegionAt 0 bs.length (byteF bs) ∗ RegionAt bs.length Lu (fun _ => 0)) (wst bs Lu) ∧ Store.WF (wst bs Lu) := by
  obtain ⟨h, hwf⟩ := wst_pre bs Lu hLf hLu h1 h2 hb
  exact ⟨sep_congr_left (fun _ => regionAt_congr (agree_of_check bs hc)) h, hwf⟩

theorem preW0 : (RegionAt 0 bW0.length (byteF bW0) ∗ RegionAt bW0.length LuW0 (fun _ => 0)) (wst bW0 LuW0) ∧
    Store.WF (wst bW0 LuW0) := pre_of bW0 LuW0 (by decide) (by decide) rfl rfl (by decide) (by decide)
theorem preW1 : (RegionAt 0 bW1.length (byteF bW1) ∗ RegionAt bW1.length LuW1 (fun _ => 0)) (wst bW1 LuW1) ∧
    Store.WF (wst bW1 LuW1) := pre_of bW1 LuW1 (by decide) (by decide) rfl rfl (by decide) (by decide)
theorem preW2 : (RegionAt 0 bW2.length (byteF bW2) ∗ RegionAt bW2.length LuW2 (fun _ => 0)) (wst bW2 LuW2) ∧
    Store.WF (wst bW2 LuW2) := pre_of bW2 LuW2 (by decide) (by decide) rfl rfl (by decide) (by decide)
theorem preW3 : (RegionAt 0 bW3.length (byteF bW3) ∗ RegionAt bW3.length LuW3 (fun _ => 0)) (wst bW3 LuW3) ∧
    Store.WF (wst bW3 LuW3) := pre_of bW3 LuW3 (by decide) (by decide) rfl rfl (by decide) (by decide)

/-! ## The terms: S1 accepts each (as TLLift) -/

theorem frag_p1 (a b c : Int) : Fragment.ok (raiseT (tl_unesc_mc a b c)) = true := rfl
theorem lift_p1 (a b c : Int) : lowerT (raiseT (tl_unesc_mc a b c)) = tl_unesc_mc a b c := rfl
theorem frag_m1 (a b c : Int) : Fragment.ok (raiseT (tl_unesc_m1_mc a b c)) = true := rfl
theorem lift_m1 (a b c : Int) : lowerT (raiseT (tl_unesc_m1_mc a b c)) = tl_unesc_m1_mc a b c := rfl
theorem frag_m2 (a b c : Int) : Fragment.ok (raiseT (tl_unesc_m2_mc a b c)) = true := rfl
theorem lift_m2 (a b c : Int) : lowerT (raiseT (tl_unesc_m2_mc a b c)) = tl_unesc_m2_mc a b c := rfl

/-! ## The route: a stuck run from a store meeting the precondition refutes every triple -/

theorem refute_of_stuck (t : Int → Int → Int → Code) (Lf Lu : Nat) (size : Int) (ff fu : Int → Int) (σ : Store)
    (hok : Fragment.ok (raiseT (t Lf size 0)) = true) (hlift : lowerT (raiseT (t Lf size 0)) = t Lf size 0)
    (hpre : (RegionAt 0 Lf ff ∗ RegionAt Lf Lu fu) σ) (hwf : Store.WF σ) (N : Nat)
    (hst : stuckB (runIR N (.run (t Lf size 0) [] [], σ)) = true) (Q : Atom₂ → Assn) :
    ¬ Triple (RegionAt 0 Lf ff ∗ RegionAt Lf Lu fu) (raiseT (t Lf size 0)) Q := by
  intro htr
  obtain ⟨hsafe, hpost⟩ := htr σ Store.empty hpre (disj_symm (disj_empty_left σ)) (by rwa [store_empty_union_right])
  have hns := s1_nostick (raiseT (t Lf size 0)) hok (σ ⊎ Store.empty) hsafe
    (fun a σ' hs => let ⟨w, _, hw, _⟩ := hpost a σ' hs; ⟨w, hw⟩)
  rw [hlift, store_empty_union_right] at hns
  obtain ⟨m, hm⟩ := runIR_irn N (.run (t Lf size 0) [] [], σ)
  obtain ⟨hst', hnd⟩ := stuckB_spec hst
  obtain ⟨w, σ', heq⟩ := hns m _ hm hst'
  exact hnd w σ' heq

/-! ## The kernel runs (fuel 400, pinned in PREDICTIONS-SUDO-TRIPLE-3 above T's largest step, 271) -/

/-- The stuck state is a `load` whose operands evaluate to (cap p, int i): the index fault at region p's cell i. -/
def stuckLoadAt (p i : Int) (s : St × Store) : Bool :=
  match s.1 with
  | .run (.letOp .load os _) ρ _ =>
      match Opd.evalL ρ os with
      | some [.const (.cap q), .const (.int j)] => decide (q = p) && decide (j = i)
      | _ => false
  | _ => false

/-- Stuck (S1's fault, not `done`), at the load of region p's cell i. -/
def stuckAt (p i : Int) (s : St × Store) : Bool := stuckB s && stuckLoadAt p i s

/-- Finished. -/
def doneB (s : St × Store) : Bool :=
  match s.1 with
  | .done _ => true
  | _ => false

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
/-- p1 on W1 (\ NUL): stuck at the load of from[2], past from's NUL. -/
theorem p1W1 : stuckAt 0 2 (runIR 400 (.run (tl_unesc_mc bW1.length LuW1 0) [] [], wst bW1 LuW1)) = true := by
  decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
/-- p1 on W2 (\ NUL AAAAA): stuck at to's probe of user_args[2] (user_args at cap 7), one past its two cells. -/
theorem p1W2 : stuckAt bW2.length 2 (runIR 400 (.run (tl_unesc_mc bW2.length LuW2 0) [] [], wst bW2 LuW2)) = true := by
  decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
/-- m1 on W1: stuck at the load of from[2]. -/
theorem m1W1 : stuckAt 0 2 (runIR 400 (.run (tl_unesc_m1_mc bW1.length LuW1 0) [] [], wst bW1 LuW1)) = true := by
  decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
/-- m2 on W3 (a NUL, size 1): stuck at to's probe of user_args[1] (user_args at cap 2), one past its one cell. -/
theorem m2W3 : stuckAt bW3.length 1 (runIR 400 (.run (tl_unesc_m2_mc bW3.length LuW3 0) [] [], wst bW3 LuW3)) = true := by
  decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
/-- SR2's controls: p2's term finishes on W0–W3 from the same stores. -/
theorem p2_controls :
    doneB (runIR 400 (.run (tl_unesc_fixed_mc bW0.length LuW0 0) [] [], wst bW0 LuW0)) = true ∧
    doneB (runIR 400 (.run (tl_unesc_fixed_mc bW1.length LuW1 0) [] [], wst bW1 LuW1)) = true ∧
    doneB (runIR 400 (.run (tl_unesc_fixed_mc bW2.length LuW2 0) [] [], wst bW2 LuW2)) = true ∧
    doneB (runIR 400 (.run (tl_unesc_fixed_mc bW3.length LuW3 0) [] [], wst bW3 LuW3)) = true := by
  decide

/-! ## SR1: the four refutations -/

theorem p1_refuted_W1 (Q : Atom₂ → Assn) :
    ¬ Triple (RegionAt 0 bW1.length (byteF bW1) ∗ RegionAt bW1.length LuW1 (fun _ => 0))
      (raiseT (tl_unesc_mc bW1.length LuW1 0)) Q :=
  refute_of_stuck tl_unesc_mc _ _ _ _ _ _ (frag_p1 _ _ _) (lift_p1 _ _ _) preW1.1 preW1.2 400
    (Bool.and_eq_true _ _ ▸ p1W1).1 Q

theorem p1_refuted_W2 (Q : Atom₂ → Assn) :
    ¬ Triple (RegionAt 0 bW2.length (byteF bW2) ∗ RegionAt bW2.length LuW2 (fun _ => 0))
      (raiseT (tl_unesc_mc bW2.length LuW2 0)) Q :=
  refute_of_stuck tl_unesc_mc _ _ _ _ _ _ (frag_p1 _ _ _) (lift_p1 _ _ _) preW2.1 preW2.2 400
    (Bool.and_eq_true _ _ ▸ p1W2).1 Q

theorem m1_refuted_W1 (Q : Atom₂ → Assn) :
    ¬ Triple (RegionAt 0 bW1.length (byteF bW1) ∗ RegionAt bW1.length LuW1 (fun _ => 0))
      (raiseT (tl_unesc_m1_mc bW1.length LuW1 0)) Q :=
  refute_of_stuck tl_unesc_m1_mc _ _ _ _ _ _ (frag_m1 _ _ _) (lift_m1 _ _ _) preW1.1 preW1.2 400
    (Bool.and_eq_true _ _ ▸ m1W1).1 Q

theorem m2_refuted_W3 (Q : Atom₂ → Assn) :
    ¬ Triple (RegionAt 0 bW3.length (byteF bW3) ∗ RegionAt bW3.length LuW3 (fun _ => 0))
      (raiseT (tl_unesc_m2_mc bW3.length LuW3 0)) Q :=
  refute_of_stuck tl_unesc_m2_mc _ _ _ _ _ _ (frag_m2 _ _ _) (lift_m2 _ _ _) preW3.1 preW3.2 400
    (Bool.and_eq_true _ _ ▸ m2W3).1 Q

/-! ## SR4: against stages 1 and 2's statements -/

/-- Stage 1's statement (`unesc_fixed_safe`'s two hypotheses, hsz and hnul), stated for a term t. -/
def Stage1 (t : Int → Int → Int → Code) : Prop :=
  ∀ (ua fr size : Int) (Lu Lf : Nat) (fu ff : Int → Int), (BitVec.ofInt 64 size).toNat ≤ Lu →
    (∃ k : Int, 0 ≤ k ∧ k < (Lf : Int) ∧ BitVec.ofInt 8 (ff (fr + k)) = 0) →
    Triple (RegionAt fr Lf ff ∗ RegionAt ua Lu fu) (raiseT (t ua size fr)) (PostU fr ua Lf Lu ff)

/-- Stage 2's statement (`unesc_m2_safe`'s one hypothesis, a zero k with k + 1 ≤ Lu), stated for a term t. -/
def Stage2 (t : Int → Int → Int → Code) : Prop :=
  ∀ (ua fr size : Int) (Lu Lf : Nat) (fu ff : Int → Int),
    (∃ k : Int, 0 ≤ k ∧ k < (Lf : Int) ∧ BitVec.ofInt 8 (ff (fr + k)) = 0 ∧ k + 1 ≤ (Lu : Int)) →
    Triple (RegionAt fr Lf ff ∗ RegionAt ua Lu fu) (raiseT (t ua size fr)) (PostU fr ua Lf Lu ff)

/-- The statements as proved are these, for p2 and m2. -/
example : Stage1 tl_unesc_fixed_mc := fun ua fr size Lu Lf fu ff => Brownfield.SU.unesc_fixed_safe ua fr size Lu Lf fu ff
example : Stage2 tl_unesc_m2_mc := fun ua fr size Lu Lf fu ff => Brownfield.SM.unesc_m2_safe ua fr size Lu Lf fu ff

/-- Stage 1's statement is FALSE for p1: W1 meets hsz (2 ≤ 2) and hnul (k = 1). -/
theorem stage1_false_p1 : ¬ Stage1 tl_unesc_mc := fun h =>
  p1_refuted_W1 _ (h bW1.length 0 LuW1 LuW1 bW1.length (fun _ => 0) (byteF bW1) (by decide)
    ⟨1, by decide, by decide, by decide⟩)

/-- Stage 1's statement is FALSE for m1: W1 again. -/
theorem stage1_false_m1 : ¬ Stage1 tl_unesc_m1_mc := fun h =>
  m1_refuted_W1 _ (h bW1.length 0 LuW1 LuW1 bW1.length (fun _ => 0) (byteF bW1) (by decide)
    ⟨1, by decide, by decide, by decide⟩)

/-- Stage 2's statement is FALSE for p1: W2 meets the caller's sizing (k = 1, k + 1 = 2 ≤ 2). -/
theorem stage2_false_p1 : ¬ Stage2 tl_unesc_mc := fun h =>
  p1_refuted_W2 _ (h bW2.length 0 LuW2 LuW2 bW2.length (fun _ => 0) (byteF bW2)
    ⟨1, by decide, by decide, by decide, by decide⟩)

/-- m2 is safe exactly as far as the caller's sizing goes: stage 1's statement (hsz and hnul, no sizing) is FALSE for m2, by W3
  (size 1 ≤ 1, a zero at k = 1, but k + 1 = 2 > 1). -/
theorem stage1_false_m2 : ¬ Stage1 tl_unesc_m2_mc := fun h =>
  m2_refuted_W3 _ (h bW3.length 0 LuW3 LuW3 bW3.length (fun _ => 0) (byteF bW3) (by decide)
    ⟨1, by decide, by decide, by decide⟩)

end Brownfield.SR

#print axioms Brownfield.SR.p1W1
#print axioms Brownfield.SR.p1W2
#print axioms Brownfield.SR.m1W1
#print axioms Brownfield.SR.m2W3
#print axioms Brownfield.SR.p2_controls
#print axioms Brownfield.SR.p1_refuted_W1
#print axioms Brownfield.SR.p1_refuted_W2
#print axioms Brownfield.SR.m1_refuted_W1
#print axioms Brownfield.SR.m2_refuted_W3
#print axioms Brownfield.SR.stage1_false_p1
#print axioms Brownfield.SR.stage1_false_m1
#print axioms Brownfield.SR.stage2_false_p1
#print axioms Brownfield.SR.stage1_false_m2
