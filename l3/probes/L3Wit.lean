/- Row 671 (O95, L3): CLOSED witnesses for `R5_frame` and `R6`, the two L3 headlines that nothing in the tree applies (the
   2026-12-03 L1–L5 statement refuter pass, refuter C's K14). Every premise is proved; nothing is carried as a hypothesis.
   R5_frame: R is a SECOND live region (three cells at base 87, allocated beside the world), the framed precondition is inhabited
   by a concrete store, and the triple read at F's decided run from that store lands at F's ret, the world at postF, R untouched.
   R6: n = 2 (sender 1 twice, one initial token, refuter C's K7 configuration), and the bound is tight there.
   The store chain σA … σ0_ok is spliced by script, verbatim, from probes/R6SeqWit.lean (row 661). -/
import VIRL3.TraceSeq
import VIRL2.Triples

namespace VIRL3.W671
open VIRL1 VIRL2 VIRL3

/-- The allocated 87-cell region at base 0, every cell 0. -/
def σA : Store := ((Store.alloc 87 Store.empty).map Prod.snd).getD Store.empty

set_option maxRecDepth 100000 in
theorem alloc_step : opStep .alloc [.const (.int 87)] (Store.empty ⊎ Store.empty) = some (.const (.cap 0), σA) := rfl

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

/-- The initial world: the ACL bit for (sender 0, topic 0) at A + 0 = 67, and ONE token in sender 0's bucket K + 0 = 83. -/
def g0 : Int → Int := fun a => if a = 67 then 1 else if a = 83 then 1 else 0

/-- The frame: LEN 24, the magic's four bytes (1297303345 = 49 + 256·71 + 65536·83 + 16777216·77), sender 0, topic 0. -/
def fr : Int → Int := fun a =>
  if a = 0 then 24 else if a = 3 then 49 else if a = 4 then 71 else if a = 5 then 83 else if a = 6 then 77 else 0

def σ0 : Store := (run₂ 90 (writeN 0 g0 87, σA)).2
def σw1 : Store := (run₂ 70 (writeN 0 fr 67, σ0)).2

set_option maxRecDepth 100000 in
theorem fin0 : (run₂ 90 (writeN 0 g0 87, σA)).1 = .ret (.const (.cap 0)) := rfl
set_option maxRecDepth 100000 in
theorem finw1 : (run₂ 70 (writeN 0 fr 67, σ0)).1 = .ret (.const (.cap 0)) := rfl

/-- A decided run as a ⟶₂ run (D's `src_steps` form). -/
theorem steps_of {n : Nat} {c : Config} {a : Atom₂} (h : (run₂ n c).1 = .ret a) : Steps₂ c (.ret a, (run₂ n c).2) :=
  Eq.mp (congrArg (Steps₂ c) (Prod.ext h rfl)) (run₂_steps n c)

/-- The initial store is exactly the region at 0, holding g0 (writeN's post, read on the whole store). -/
theorem σ0_ok : RegionAt 0 87 (fun a => if 0 ≤ a ∧ a < 0 + ((87 : Nat) : Int) then g0 a else (fun _ => 0) a) σ0 ∧
    Store.WF σ0 := by
  obtain ⟨-, -, hwf, -, hR⟩ := triple_whole (writeN_triple 0 g0 87 (fun _ => 0) (le_refl _)) σA_ok.1 σA_ok.2
    (steps_of fin0)
  exact ⟨hR, hwf⟩

/-! ## R5_frame: a closed witness with a non-trivial frame R, landing at F's ret. -/

/-- The world after the caller's frame write: writeN's post over σ0's contents (an emitting frame: sender 0, topic 0). -/
def fw : Int → Int := fun a => if 0 ≤ a ∧ a < 0 + ((67 : Nat) : Int) then fr a else
  (fun a => if 0 ≤ a ∧ a < 0 + ((87 : Nat) : Int) then g0 a else (fun _ => 0) a) a

/-- σw1 is exactly the region at 0 holding fw, and well formed (writeN's triple, read on the whole store). -/
theorem σw1_ok : RegionAt 0 87 fw σw1 ∧ Store.WF σw1 := by
  obtain ⟨-, -, hwf, -, hR⟩ := triple_whole (writeN_triple 0 fr 67 _ (by decide)) σ0_ok.1 σ0_ok.2 (steps_of finw1)
  exact ⟨hR, hwf⟩

/-- R's region: three cells allocated beside the world, at alloc's base 87 (the world's end). -/
def σB : Store := ((opStep .alloc [.const (.int 3)] (Store.empty ⊎ σw1)).map Prod.snd).getD Store.empty

set_option maxRecDepth 100000 in
theorem allocB : opStep .alloc [.const (.int 3)] (Store.empty ⊎ σw1) = some (.const (.cap 87), σB) := rfl

theorem σB_split : ∃ σq, σB = σq ⊎ σw1 ∧ Store.Disj σq σw1 ∧ Store.WF σB ∧ RegionAt 87 3 (fun _ => 0) σq := by
  obtain ⟨v, σq, hop, hd, hwf, p, hv, hR⟩ := alloc_axiom 3 (by decide) Store.empty σw1 rfl (disj_empty_left _)
    (by rw [Store.empty_union]; exact σw1_ok.2)
  rw [allocB, Option.some.injEq, Prod.mk.injEq] at hop
  obtain ⟨h1, h2⟩ := hop
  rw [← h1] at hv
  cases hv
  exact ⟨σq, h2, hd, by rw [h2]; exact hwf, hR⟩

/-- The framed precondition is INHABITED: σB is the world at 0 beside R's region at 87. -/
theorem preB : (RegionAt 0 87 fw ∗ RegionAt 87 3 (fun _ => 0)) σB := by
  obtain ⟨σq, h2, hd, -, hR⟩ := σB_split
  exact ⟨σw1, σq, disj_symm hd, by rw [h2]; exact union_comm_disj hd, σw1_ok.1, hR⟩

theorem σB_wf : Store.WF σB := by
  obtain ⟨-, -, -, hwf, -⟩ := σB_split
  exact hwf

set_option maxRecDepth 100000 in
theorem fincB : (run₂ 80 (closeAt 0 F, σB)).1 = .ret (.const (.cap 0)) := rfl

/-- At fw, F takes its EMIT branch (decided). -/
theorem fw_emits : Emits fw 0 := by
  unfold Emits; decide

/-- **R5_frame, closed.** R4's four premises decided at fw; the framed precondition inhabited by σB; and the triple read at F's
    decided run from σB: the ret of the world's capability, the whole store well formed, the world at postF and R untouched. -/
theorem w_R5_frame : (RegionAt 0 87 fw ∗ RegionAt 87 3 (fun _ => 0)) σB ∧
    ∃ σ', Steps₂ (closeAt 0 F, σB) (.ret (.const (.cap 0)), σ') ∧ Store.WF σ' ∧
      (RegionAt 0 87 (postF fw 0) ∗ RegionAt 87 3 (fun _ => 0)) σ' := by
  obtain ⟨v, -, hwf', hQ⟩ := triple_whole
    (R5_frame (p := 0) (f := fw) (RegionAt 87 3 (fun _ => 0)) (by decide) (by decide) (by decide) (by decide))
    preB σB_wf (steps_of fincB)
  exact ⟨preB, _, steps_of fincB, hwf', (sep_pure_left hQ).2⟩

/-! ## R6: a closed witness at n = 2, the bound tight (refuter C's K7 configuration). -/

/-- An EMITTING world at base p: LEN 24, the magic, sender 1, topic 2, ACL cell 67 + 1·4 + 2 = 73 set, bucket 84 holds `tok`. -/
def fE (p tok : Int) : Int → Int := fun a =>
  if a = p + 0 then 24 else if a = p + 3 then 49 else if a = p + 4 then 71 else if a = p + 5 then 83
  else if a = p + 6 then 77 else if a = p + 7 then 1 else if a = p + 11 then 2 else if a = p + 73 then 1
  else if a = p + 84 then tok else 0

theorem inr (p tok : Int) : InRange p (fE p tok) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [SvA, TvA, fE] <;> omega

theorem first_yes : Emits (withFrame 100 (fE 100 1) (fE 100 7)) 100 ∧ SvA (withFrame 100 (fE 100 1) (fE 100 7)) 100 = 1 := by
  unfold Emits; decide

theorem second_no : ¬ Emits (withFrame 100 (postF (withFrame 100 (fE 100 1) (fE 100 7)) 100) (fE 100 7)) 100 := by
  rintro ⟨-, -, -, h⟩
  have hb := post_bucket 100 1 (fE 100 1) (fE 100 7) (inr 100 7) (by decide) (by decide)
  rw [if_pos first_yes] at hb
  have hk : bktA (withFrame 100 (postF (withFrame 100 (fE 100 1) (fE 100 7)) 100) (fE 100 7)) 100 = 100 + (83 + 1) := by
    simp [bktA, SvA, withFrame, fE]
  rw [hk] at h
  have hw : withFrame 100 (postF (withFrame 100 (fE 100 1) (fE 100 7)) 100) (fE 100 7) (100 + (83 + 1))
      = postF (withFrame 100 (fE 100 1) (fE 100 7)) 100 (100 + (83 + 1)) := by simp [withFrame]
  rw [hw, hb] at h
  have : (fE 100 1) (100 + (83 + 1)) = 1 := by decide
  omega

/-- **R6, closed, at n = 2:** sender 1, two emitting-shaped frames, ONE initial token. Every premise is proved; the bound holds
    and is TIGHT here: the first call emits and the second does not (the bucket it meets is postF's 0). -/
theorem w_R6 : (emitsBy 100 1 (fE 100 1) [fE 100 7, fE 100 7] : Int) ≤ (fE 100 1) (100 + (83 + 1)) ∧
    emitsBy 100 1 (fE 100 1) [fE 100 7, fE 100 7] = 1 ∧ (fE 100 1) (100 + (83 + 1)) = 1 := by
  refine ⟨R6 100 1 (by decide) (by decide) [fE 100 7, fE 100 7] (fE 100 1)
    (by intro x h; simp at h; subst h; exact inr 100 7) (by decide), ?_, by decide⟩
  simp only [emitsBy]
  rw [if_pos first_yes, if_neg (fun h => second_no h.1)]

end VIRL3.W671

#print axioms VIRL3.W671.w_R5_frame
#print axioms VIRL3.W671.fw_emits
#print axioms VIRL3.W671.w_R6
