/-
  STATUS-vir row 729 (PREDICTIONS-CARES-VERSIONS-X86-MAIN, object N1): a LINEAR no-RES check for a word run, and the step that
  takes a G-shaped conclusion to its MAIN side. Generic; names no program.
  - `okRun L tbl n s`: walking the run from s with fuel n, no state has a reason to return RES at L, and the run stops (a state
    with no step) within the fuel. One pass, where WRunDet's `∀ j ≤ K` form recomputes the run at every j;
  - `okRun_sound`: then no state any `WN` run from s reaches has a reason to return RES;
  - `left_of_noRes`: `∃ mm, A mm ∨ (∃ j Wr, WN tbl j s Wr ∧ ResWhy L Wr.1 ∧ E mm)` and no-RES give `∃ mm, A mm`.
-/
import Brownfield.S2B.WRunDet

namespace Brownfield.WRD
open VIRC

/-- The run from s, walked with fuel n: every state has no reason to return RES at L, and one has no step before the fuel ends. -/
def okRun (L : S3.Lay3) (tbl : Table) : Nat → WSt × WMem → Bool
  | 0, _ => false
  | n + 1, s => !decide (S3.ResWhy L s.1) && (match stepW tbl s with
    | none => true
    | some s' => okRun L tbl n s')

/-- **okRun_sound.** A walk that succeeds covers every state a `WN` run from s reaches. -/
theorem okRun_sound {L : S3.Lay3} {tbl : Table} : ∀ {n : Nat} {s : WSt × WMem}, okRun L tbl n s = true →
    ∀ j W, WN tbl j s W → ¬ S3.ResWhy L W.1
  | 0, _, h, _, _, _ => by simp [okRun] at h
  | n + 1, s, h, _, _, hW => by
      unfold okRun at h
      cases hd : decide (S3.ResWhy L s.1) with
      | true => rw [hd] at h; simp at h
      | false =>
        rw [hd] at h
        have hs : ¬ S3.ResWhy L s.1 := of_decide_eq_false hd
        cases hW with
        | refl => exact hs
        | @step m _ s' _ hst hW' =>
          rw [hst] at h
          exact okRun_sound (n := n) (s := s') h m _ hW'

/-- **left_of_noRes.** G's conclusion at one input, with its resource side refuted, is its main side. -/
theorem left_of_noRes {tbl : Table} {L : S3.Lay3} {s : WSt × WMem} {M : Type} {A E : M → Prop}
    (h : ∃ mm, A mm ∨ ∃ j Wr, WN tbl j s Wr ∧ S3.ResWhy L Wr.1 ∧ E mm)
    (hno : ∀ j W, WN tbl j s W → ¬ S3.ResWhy L W.1) : ∃ mm, A mm := by
  obtain ⟨mm, hA | ⟨j, Wr, hW, hR, -⟩⟩ := h
  · exact ⟨mm, hA⟩
  · exact absurd hR (hno j Wr hW)

end Brownfield.WRD

#print axioms Brownfield.WRD.okRun_sound
#print axioms Brownfield.WRD.left_of_noRes
