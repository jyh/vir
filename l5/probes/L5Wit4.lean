/- Row 684 (O95, L5): a CLOSED witness for `R5_frame₅`, the L5 root that `chain_close.py` found applied nowhere
   (harness/HEADLINE-APPS-2026-12-03.md ADDENDUM 2); the chain to `frame₅` ends at it.
   R4₅'s four premises are decided at the all-zero world at base 0. R is a SECOND live region: three cells at base 87,
   allocated beside the world. The framed precondition is inhabited by a concrete store, built by two decided allocs
   (L3Wit's construction, with the all-zero world in place of L3Wit's emitting one). The triple is read at F₅'s decided
   run from that store: the ret of the world's capability, the whole store well formed, the world at postF and R untouched.
   LIMIT: at the all-zero world F takes a DROP path (LEN 0 is short), not the emit path L3Wit reads. -/
import VIRL5

namespace VIRL5.W684F
open VIRL1 VIRL2 VIRL3 VIRL5

theorem steps_of {n : Nat} {c : Config₅} {a : Atom₅} (h : (run₅ n c).1 = .ret a) : Steps₅ c (.ret a, (run₅ n c).2) :=
  Eq.mp (congrArg (Steps₅ c) (Prod.ext h rfl)) (run₅_steps n c)

/-- The allocated 87-cell region at base 0, every cell 0. -/
def σA : Store := ((Store.alloc 87 Store.empty).map Prod.snd).getD Store.empty

set_option maxRecDepth 100000 in
theorem alloc_step : VIRL2.opStep .alloc [.const (.int 87)] (Store.empty ⊎ Store.empty) = some (.const (.cap 0), σA) := rfl

theorem σA_ok : RegionAt 0 87 (fun _ => 0) σA ∧ Store.WF σA := by
  obtain ⟨v, σq, hop, -, hwf, p, hv, hR⟩ := alloc_axiom 87 (by decide) Store.empty Store.empty rfl (disj_empty_left _)
    (by rw [Store.union_empty]; exact wf_empty)
  rw [alloc_step, Option.some.injEq, Prod.mk.injEq, Store.union_empty] at hop
  obtain ⟨h1, h2⟩ := hop
  rw [Store.union_empty] at hwf
  subst h2
  rw [← h1] at hv
  cases hv
  exact ⟨hR, hwf⟩

/-- R's region: three cells allocated beside the world, at alloc's base 87 (the world's end). -/
def σB : Store := ((VIRL2.opStep .alloc [.const (.int 3)] (Store.empty ⊎ σA)).map Prod.snd).getD Store.empty

set_option maxRecDepth 100000 in
theorem allocB : VIRL2.opStep .alloc [.const (.int 3)] (Store.empty ⊎ σA) = some (.const (.cap 87), σB) := rfl

theorem σB_split : ∃ σq, σB = σq ⊎ σA ∧ Store.Disj σq σA ∧ Store.WF σB ∧ RegionAt 87 3 (fun _ => 0) σq := by
  obtain ⟨v, σq, hop, hd, hwf, p, hv, hR⟩ := alloc_axiom 3 (by decide) Store.empty σA rfl (disj_empty_left _)
    (by rw [Store.empty_union]; exact σA_ok.2)
  rw [allocB, Option.some.injEq, Prod.mk.injEq] at hop
  obtain ⟨h1, h2⟩ := hop
  rw [← h1] at hv
  cases hv
  exact ⟨σq, h2, hd, by rw [h2]; exact hwf, hR⟩

/-- The framed precondition is INHABITED: σB is the world at 0 beside R's region at 87. -/
theorem preB : (RegionAt 0 87 (fun _ => 0) ∗ RegionAt 87 3 (fun _ => 0)) σB := by
  obtain ⟨σq, h2, hd, -, hR⟩ := σB_split
  exact ⟨σA, σq, disj_symm hd, by rw [h2]; exact union_comm_disj hd, σA_ok.1, hR⟩

theorem σB_wf : Store.WF σB := by
  obtain ⟨-, -, -, hwf, -⟩ := σB_split
  exact hwf

set_option maxRecDepth 100000 in
theorem F₅_run : (run₅ 80 (F₅.subst 0 (.const (.cap 0)), σB ⊎ Store.empty)).1 = .ret (.const (.cap 0)) := rfl

/-- **R5_frame₅, closed.** R4₅'s four premises decided at the all-zero world; the framed precondition inhabited by σB; and
    the triple read at F₅'s decided run from σB: the ret of the world's capability, the whole store well formed, the world at
    postF, and R's region untouched. -/
theorem w_R5_frame₅ : (RegionAt 0 87 (fun _ => 0) ∗ RegionAt 87 3 (fun _ => 0)) σB ∧
    ∃ σ' σ1 σ2, Steps₅ (F₅.subst 0 (.const (.cap 0)), σB ⊎ Store.empty) (.ret (.const (.cap 0)), σ') ∧ Store.WF σ' ∧
      σ' = (σ1 ⊎ σ2) ⊎ Store.empty ∧ RegionAt 0 87 (postF (fun _ => 0) 0) σ1 ∧ RegionAt 87 3 (fun _ => 0) σ2 := by
  have ht := R5_frame₅ (p := 0) (f := fun _ => 0) (RegionAt 87 3 (fun _ => 0)) (by decide) (by decide) (by decide)
    (by decide)
  have hs := steps_of F₅_run
  obtain ⟨-, hpost, -⟩ := ht σB Store.empty preB (disj_symm (disj_empty_left _)) (by rw [Store.union_empty]; exact σB_wf)
  obtain ⟨v, σq, -, -, hσ, hwf, σ1, σ2, -, h12, ⟨-, -, hR1⟩, hR2⟩ := hpost _ _ hs
  exact ⟨preB, _, σ1, σ2, hs, hwf, by rw [hσ, h12], hR1, hR2⟩

end VIRL5.W684F

#print axioms VIRL5.W684F.w_R5_frame₅
