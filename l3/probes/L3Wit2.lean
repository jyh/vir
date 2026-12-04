/- Row 672 (O95, L3): refuter D's UNRUN K7 and K9 sub-parts and refuter C's R6-at-two-tokens, closed. Every premise is proved;
   nothing is carried as a hypothesis.
   - R4 read THROUGH a refusing world (the frame's ACL bit clear) at F's decided run: the ret, the world at postF, the refusal
     code 2 in the out cell.
   - R4 at LEN = NW (64), an emitting frame, read at F's decided run.
   - R6 with TWO initial tokens: both calls emit, and the bound is tight at 2.
   - R6 with a SECOND sender in the list: a sender-2 frame, then a sender-1 frame; sender 1's count is 1, tight.
   The store chain σA … σ0_ok is spliced by script, verbatim, from probes/R6SeqWit.lean (row 661). -/
import VIRL3.TraceSeq
import VIRL2.Triples

namespace VIRL3.W672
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

/-! ## R4 read through a refusing world, and at LEN = NW, each at F's decided run. -/

/-- A REFUSING frame: fr with topic 1, so its ACL cell 67 + 0·4 + 1 = 68 holds 0 in g0. -/
def frR : Int → Int := fun a => if a = 11 then 1 else fr a

/-- An emitting frame at LEN = NW = 64. -/
def frN : Int → Int := fun a => if a = 0 then 64 else fr a

def σwR : Store := (run₂ 70 (writeN 0 frR 67, σ0)).2
def σwN : Store := (run₂ 70 (writeN 0 frN 67, σ0)).2

set_option maxRecDepth 100000 in
theorem finwR : (run₂ 70 (writeN 0 frR 67, σ0)).1 = .ret (.const (.cap 0)) := rfl
set_option maxRecDepth 100000 in
theorem finwN : (run₂ 70 (writeN 0 frN 67, σ0)).1 = .ret (.const (.cap 0)) := rfl
set_option maxRecDepth 100000 in
theorem fincR : (run₂ 80 (closeAt 0 F, σwR)).1 = .ret (.const (.cap 0)) := rfl
set_option maxRecDepth 100000 in
theorem fincN : (run₂ 80 (closeAt 0 F, σwN)).1 = .ret (.const (.cap 0)) := rfl

/-- σ0's contents, as σ0_ok states them. -/
def g0c : Int → Int := fun a => if 0 ≤ a ∧ a < 0 + ((87 : Nat) : Int) then g0 a else (fun _ => 0) a

def fwR : Int → Int := fun a => if 0 ≤ a ∧ a < 0 + ((67 : Nat) : Int) then frR a else g0c a
def fwN : Int → Int := fun a => if 0 ≤ a ∧ a < 0 + ((67 : Nat) : Int) then frN a else g0c a

theorem σwR_ok : RegionAt 0 87 fwR σwR ∧ Store.WF σwR := by
  obtain ⟨-, -, hwf, -, hR⟩ := triple_whole (writeN_triple 0 frR 67 _ (by decide)) σ0_ok.1 σ0_ok.2 (steps_of finwR)
  exact ⟨hR, hwf⟩

theorem σwN_ok : RegionAt 0 87 fwN σwN ∧ Store.WF σwN := by
  obtain ⟨-, -, hwf, -, hR⟩ := triple_whole (writeN_triple 0 frN 67 _ (by decide)) σ0_ok.1 σ0_ok.2 (steps_of finwN)
  exact ⟨hR, hwf⟩

theorem fwR_refuses : 24 ≤ fwR (0 + 0) ∧ ¬ Emits fwR 0 := by
  refine ⟨by decide, ?_⟩
  unfold Emits; decide

theorem fwN_emits : fwN (0 + 0) = NW ∧ Emits fwN 0 := by
  refine ⟨by decide, ?_⟩
  unfold Emits; decide

/-- The refusal's post-state: the out cell p + 1 holds the refusal code 2. -/
theorem post_refusal : postF fwR 0 (0 + 1) = 2 := by
  unfold postF
  rw [if_pos fwR_refuses.1, if_neg fwR_refuses.2]
  simp

/-- **R4 through a refusing world, closed:** R4's four premises decided at fwR; its precondition is σwR's own region; at F's
    decided run from σwR it lands at the ret, the world at postF, which holds the refusal code 2. -/
theorem w_R4_refuse : ∃ σ', Steps₂ (closeAt 0 F, σwR) (.ret (.const (.cap 0)), σ') ∧ Store.WF σ' ∧
    RegionAt 0 87 (postF fwR 0) σ' ∧ ¬ Emits fwR 0 ∧ postF fwR 0 (0 + 1) = 2 := by
  obtain ⟨v, -, hwf', hQ⟩ := triple_whole (R4 (p := 0) (f := fwR) (by decide) (by decide) (by decide) (by decide))
    σwR_ok.1 σwR_ok.2 (steps_of fincR)
  exact ⟨_, steps_of fincR, hwf', hQ.2, fwR_refuses.2, post_refusal⟩

/-- **R4 at LEN = NW, closed:** the same, at an emitting frame whose LEN cell holds NW. -/
theorem w_R4_NW : ∃ σ', Steps₂ (closeAt 0 F, σwN) (.ret (.const (.cap 0)), σ') ∧ Store.WF σ' ∧
    RegionAt 0 87 (postF fwN 0) σ' ∧ fwN (0 + 0) = NW ∧ Emits fwN 0 := by
  obtain ⟨v, -, hwf', hQ⟩ := triple_whole (R4 (p := 0) (f := fwN) (by decide) (by decide) (by decide) (by decide))
    σwN_ok.1 σwN_ok.2 (steps_of fincN)
  exact ⟨_, steps_of fincN, hwf', hQ.2, fwN_emits⟩

/-! ## R6 at two tokens, and with a second sender in the list. -/

/-- An EMITTING world at base p: LEN 24, the magic, sender 1, topic 2, ACL cell 67 + 1·4 + 2 = 73 set, bucket 84 holds `tok`. -/
def fE (p tok : Int) : Int → Int := fun a =>
  if a = p + 0 then 24 else if a = p + 3 then 49 else if a = p + 4 then 71 else if a = p + 5 then 83
  else if a = p + 6 then 77 else if a = p + 7 then 1 else if a = p + 11 then 2 else if a = p + 73 then 1
  else if a = p + 84 then tok else 0

/-- A sender-2 frame at base 100 (fE 100 7 with its sender cell 2). -/
def fS2 : Int → Int := fun a => if a = 100 + 7 then 2 else fE 100 7 a

theorem inr (p tok : Int) : InRange p (fE p tok) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [SvA, TvA, fE] <;> omega

theorem inrS2 : InRange 100 fS2 := by
  unfold InRange SvA TvA fS2 fE; decide

theorem first2 : Emits (withFrame 100 (fE 100 2) (fE 100 7)) 100 ∧ SvA (withFrame 100 (fE 100 2) (fE 100 7)) 100 = 1 := by
  unfold Emits; decide

/-- The second call, after the first EMITTED: its bucket holds 2 − 1 = 1, so it emits again. -/
theorem second2 : Emits (withFrame 100 (postF (withFrame 100 (fE 100 2) (fE 100 7)) 100) (fE 100 7)) 100 ∧
    SvA (withFrame 100 (postF (withFrame 100 (fE 100 2) (fE 100 7)) 100) (fE 100 7)) 100 = 1 := by
  have hb := post_bucket 100 1 (fE 100 2) (fE 100 7) (inr 100 7) (by decide) (by decide)
  rw [if_pos first2] at hb
  have hS : SvA (withFrame 100 (postF (withFrame 100 (fE 100 2) (fE 100 7)) 100) (fE 100 7)) 100 = 1 := by
    simp [SvA, withFrame, fE]
  have hT : TvA (withFrame 100 (postF (withFrame 100 (fE 100 2) (fE 100 7)) 100) (fE 100 7)) 100 = 2 := by
    simp [TvA, withFrame, fE]
  have hacl : aclA (withFrame 100 (postF (withFrame 100 (fE 100 2) (fE 100 7)) 100) (fE 100 7)) 100 = 173 := by
    simp only [aclA, hS, hT]; decide
  have hbkt : bktA (withFrame 100 (postF (withFrame 100 (fE 100 2) (fE 100 7)) 100) (fE 100 7)) 100 = 100 + (83 + 1) := by
    simp only [bktA, hS]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, hS⟩
  · simp [withFrame, fE]
  · simp [MgA, MAGIC, withFrame, fE]
  · rw [hacl]
    have hw : withFrame 100 (postF (withFrame 100 (fE 100 2) (fE 100 7)) 100) (fE 100 7) 173
        = postF (withFrame 100 (fE 100 2) (fE 100 7)) 100 173 := by simp [withFrame]
    rw [hw, R5_contents _ _ _ (by simp [bktA, SvA, withFrame, fE]) (by decide) (by decide)]
    simp [withFrame, fE]
  · rw [hbkt]
    have hw : withFrame 100 (postF (withFrame 100 (fE 100 2) (fE 100 7)) 100) (fE 100 7) (100 + (83 + 1))
        = postF (withFrame 100 (fE 100 2) (fE 100 7)) 100 (100 + (83 + 1)) := by simp [withFrame]
    rw [hw, hb]
    decide

/-- **R6 at TWO tokens, closed and tight:** sender 1, two emitting frames, two initial tokens: both calls emit. -/
theorem w_R6_two : (emitsBy 100 1 (fE 100 2) [fE 100 7, fE 100 7] : Int) ≤ (fE 100 2) (100 + (83 + 1)) ∧
    emitsBy 100 1 (fE 100 2) [fE 100 7, fE 100 7] = 2 ∧ (fE 100 2) (100 + (83 + 1)) = 2 := by
  refine ⟨R6 100 1 (by decide) (by decide) [fE 100 7, fE 100 7] (fE 100 2)
    (by intro x h; simp at h; subst h; exact inr 100 7) (by decide), ?_, by decide⟩
  simp only [emitsBy]
  rw [if_pos first2, if_pos second2]

/-- The sender-2 call does not count for sender 1. -/
theorem s2_first : ¬ (Emits (withFrame 100 (fE 100 1) fS2) 100 ∧ SvA (withFrame 100 (fE 100 1) fS2) 100 = 1) := by
  rintro ⟨-, h⟩
  have : SvA (withFrame 100 (fE 100 1) fS2) 100 = 2 := by unfold SvA withFrame fS2 fE; decide
  omega

/-- The sender-1 call after it: the sender-2 call did not touch sender 1's bucket or the ACL cell, so it emits. -/
theorem s2_second : Emits (withFrame 100 (postF (withFrame 100 (fE 100 1) fS2) 100) (fE 100 7)) 100 ∧
    SvA (withFrame 100 (postF (withFrame 100 (fE 100 1) fS2) 100) (fE 100 7)) 100 = 1 := by
  have hS : SvA (withFrame 100 (postF (withFrame 100 (fE 100 1) fS2) 100) (fE 100 7)) 100 = 1 := by
    simp [SvA, withFrame, fE]
  have hT : TvA (withFrame 100 (postF (withFrame 100 (fE 100 1) fS2) 100) (fE 100 7)) 100 = 2 := by
    simp [TvA, withFrame, fE]
  have hbk2 : bktA (withFrame 100 (fE 100 1) fS2) 100 = 100 + (83 + 2) := by
    simp [bktA, SvA, withFrame, fS2, fE]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, hS⟩
  · simp [withFrame, fE]
  · simp [MgA, MAGIC, withFrame, fE]
  · rw [show aclA (withFrame 100 (postF (withFrame 100 (fE 100 1) fS2) 100) (fE 100 7)) 100 = 173 by
      simp only [aclA, hS, hT]; decide]
    have hw : withFrame 100 (postF (withFrame 100 (fE 100 1) fS2) 100) (fE 100 7) 173
        = postF (withFrame 100 (fE 100 1) fS2) 100 173 := by simp [withFrame]
    rw [hw, R5_contents _ _ _ (by rw [hbk2]; decide) (by decide) (by decide)]
    simp [withFrame, fE]
  · rw [show bktA (withFrame 100 (postF (withFrame 100 (fE 100 1) fS2) 100) (fE 100 7)) 100 = 184 by
      simp only [bktA, hS]; decide]
    have hw : withFrame 100 (postF (withFrame 100 (fE 100 1) fS2) 100) (fE 100 7) 184
        = postF (withFrame 100 (fE 100 1) fS2) 100 184 := by simp [withFrame]
    rw [hw, R5_contents _ _ _ (by rw [hbk2]; decide) (by decide) (by decide)]
    simp [withFrame, fE]

/-- **R6 with a SECOND sender in the list, closed and tight:** a sender-2 frame, then a sender-1 frame, one token for
    sender 1: sender 1's count is 1. -/
theorem w_R6_second_sender : (emitsBy 100 1 (fE 100 1) [fS2, fE 100 7] : Int) ≤ (fE 100 1) (100 + (83 + 1)) ∧
    emitsBy 100 1 (fE 100 1) [fS2, fE 100 7] = 1 := by
  have hin : ∀ x ∈ [fS2, fE 100 7], InRange 100 x := by
    intro x h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact inrS2
    · exact inr 100 7
  refine ⟨R6 100 1 (by decide) (by decide) [fS2, fE 100 7] (fE 100 1) hin (by decide), ?_⟩
  simp only [emitsBy]
  rw [if_neg s2_first, if_pos s2_second]

end VIRL3.W672

#print axioms VIRL3.W672.w_R4_refuse
#print axioms VIRL3.W672.w_R4_NW
#print axioms VIRL3.W672.w_R6_two
#print axioms VIRL3.W672.w_R6_second_sender
