/-
  STATUS-vir row 728 (PREDICTIONS-CARES-SIZE-X86-MAIN, object M1): the word machine is a FUNCTION, so every state a word run
  reaches is the evaluated run at its step count. Generic; names no program.
  - `runWS`: `runW` keeping the memory, stopping where `stepW` has no step;
  - `wn_eq_runWS`: a `WN` run of j steps ends at `runWS … j`;
  - `runWS_stop`: past a stopped state the evaluated run does not move;
  - `noRes_of_runWS`: if the evaluated run stops by K and no state up to K has a reason to return RES, no reached state does;
  - `resWhyDec`: `S3.ResWhy L` is decidable by its definition (no cast, so a kernel `decide` reduces it).
  `S3.resWhy_false` (s3/S3/ResFree.lean) closes the RES side for an EMPTY table from the layout's room; this file is for a run
  whose table is not empty, at one input.
-/
import S3.Step3

namespace Brownfield.WRD
open VIRC

/-- The word run by evaluation, keeping the memory: n steps, or fewer where `stepW` has none. -/
def runWS (tbl : Table) : Nat → WSt × WMem → WSt × WMem
  | 0, s => s
  | n + 1, s => match stepW tbl s with
    | some s' => runWS tbl n s'
    | none => s

/-- A `WN` run of j steps ends at the evaluated run of j steps. -/
theorem wn_eq_runWS {tbl : Table} {j : Nat} {s W : WSt × WMem} (h : WN tbl j s W) : W = runWS tbl j s := by
  induction h with
  | refl => rfl
  | step hs _ ih => simp only [runWS, hs]; exact ih

/-- Past a state with no step, the evaluated run does not move. -/
theorem runWS_stop {tbl : Table} : ∀ {K j : Nat} {s : WSt × WMem}, stepW tbl (runWS tbl K s) = none → K ≤ j →
    runWS tbl j s = runWS tbl K s
  | 0, 0, _, _, _ => rfl
  | 0, j + 1, s, h, _ => by
      have h0 : stepW tbl s = none := h
      simp only [runWS, h0]
  | K + 1, 0, _, _, hle => (Nat.not_succ_le_zero K hle).elim
  | K + 1, j + 1, s, h, hle => by
      cases hs : stepW tbl s with
      | none => simp only [runWS, hs]
      | some s' =>
        have h' : stepW tbl (runWS tbl K s') = none := by simpa only [runWS, hs] using h
        simp only [runWS, hs]
        exact runWS_stop h' (by omega)

/-- **noRes_of_runWS.** If the evaluated run from s stops by step K and no state up to K has a reason to return RES at L, then
    no state any `WN` run from s reaches has one. -/
theorem noRes_of_runWS {tbl : Table} {L : S3.Lay3} {K : Nat} {s : WSt × WMem}
    (hstop : stepW tbl (runWS tbl K s) = none) (hno : ∀ j, j ≤ K → ¬ S3.ResWhy L (runWS tbl j s).1) :
    ∀ j W, WN tbl j s W → ¬ S3.ResWhy L W.1 := by
  intro j W hW
  rw [wn_eq_runWS hW]
  rcases Nat.le_total j K with hj | hj
  · exact hno j hj
  · rw [runWS_stop hstop hj]
    exact hno K (Nat.le_refl K)

/-- `S3.ResWhy L` by its definition: ENV or STACK outgrown at a `run` state, never elsewhere. Built by `inferInstanceAs` and
    `isFalse id` (definitional unfolding only), so a kernel `decide` reduces it. -/
instance resWhyDec (L : S3.Lay3) : DecidablePred (S3.ResWhy L)
  | .run c ρ k => inferInstanceAs (Decidable
      (L.env0.toNat - L.envLo.toNat < 8 * (ρ.length + S3.kSize k + S3.grow c) ∨
        L.rsp0.toNat + 8 - L.stkLo.toNat < 16 * (((c, ρ) :: k).length + 1) + 8))
  | .done _ => isFalse id
  | .fault => isFalse id
  | .ovf => isFalse id

end Brownfield.WRD

#print axioms Brownfield.WRD.wn_eq_runWS
#print axioms Brownfield.WRD.runWS_stop
#print axioms Brownfield.WRD.noRes_of_runWS
