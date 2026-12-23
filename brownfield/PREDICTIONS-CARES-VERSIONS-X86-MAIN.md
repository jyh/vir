# PREDICTIONS — STATUS-vir row 729: the MAIN side of all four conjuncts of `cares_versions_x86_closedV`

Pinned 2026-12-05 by the 173rd vir head on local branch `brownfield-layer`, BEFORE Brownfield/S2B/WRunOk.lean or
Brownfield/S2B/X86MainEv.lean exists and before any Lean for either. The price input is MEASURED and committed: bf-466
(attempts/X86MainEvProbe.lean, c9571d0): at "a" the count's word run stops at **108**, each writer's at **608**, all end
`done [3]`, at most 46 ENV words and 2 frames on the way. The size function's run is row 728's (33). The red's site is fixed in a
dated addendum after the object is written and before the red is built; the predictions here do not move.

## The price (why a new lemma)
Row 728 checked `∀ j ≤ K, ¬ ResWhy` by recomputing the run from the start at every j: quadratic, about 34²/2 steps for the size
function. At K = 608 that is about 185,000 evaluated steps per writer. A LINEAR check walks the run once. Price: 1 generic file, 1
instance file, 1 red: **3–5 logs**.

## The objects
- **N1** Brownfield/S2B/WRunOk.lean (generic, names no program): `okRun L tbl : Nat → WSt × WMem → Bool` (fuel n: the state has no
  reason to return RES, and either it has no step or `okRun` holds of its successor at n − 1; false at fuel 0);
  `okRun_sound : okRun L tbl n s = true → ∀ j W, WN tbl j s W → ¬ S3.ResWhy L W.1` (induction on n, cases on WN); and
  `left_of_noRes`: from `∃ mm, A mm ∨ ∃ j Wr, WN tbl j s Wr ∧ S3.ResWhy L Wr.1 ∧ E mm` and the no-RES fact, `∃ mm, A mm`.
- **N2** Brownfield/S2B/X86MainEv.lean: the three start states (read from `cares_versions_x86_closedV`'s own statement, bf-461
  :494); `okK : okRun layZ … 109 … = true`, `okW : okRun layW … 609 … = true`, `okE : okRun layW … 609 … = true`, each by
  `decide +kernel` (fuel = K + 1, the states 0..K); `cares_versions_x86_mainV`: the four conjuncts' MAIN sides, its type INFERRED
  from `closedV` through `left_of_noRes` (no statement typed by hand), the size conjunct by row 728's `noRes_of_runWS stopZ noResZ`.

## Predictions
| id | prediction |
|---|---|
| MV1 | N1 GREEN at its first build; `okRun_sound` and `left_of_noRes` within [propext, Classical.choice, Quot.sound]. |
| MV2 | `okK`, `okW`, `okE` GREEN by `decide +kernel` at the fuels above; no reached state of any of the three runs has a reason to return RES (if one does, that conjunct's main side is NOT provable at its layout: a FINDING, posted with the state). |
| MV3 | `#check @cares_versions_x86_mainV` prints a conjunction of four `∃ mm, ∃ ws m', S3.R3 … (.done ws, m') … ∧ VIRC.B.VRel …` with NO disjunct and NO hypothesis; axioms within the three; 0 `sorry`. |
| MV4 | **The red** (attempts/X86MainEvMutF.lean, audit mode): `okW` at fuel 608 (one short: the walk runs out at the state that has no step). **Exactly ONE error, at `okW`'s `decide`**; `okE` and `okK` are untouched, and `mainV` elaborates against the failed `okW`. |
| MV5 | **Budget ≤ 5 logs** at P2, never ahead of a runnable O95 row. Row 729's own commits ADD files only: `git diff --name-only --diff-filter=MDR` over EACH of this row's commits lists 0 files (scoped per commit, the defect row 728's MZ5 named). |

## What would show this file wrong
a reached state with `ResWhy` true at its layout; a kernel `decide` that cannot finish one 609-state walk (a measured wall,
posted); an axiom beyond the three; a disjunct or hypothesis left on `mainV`; the red firing anywhere but `okW` or more than once;
this file edited after either object exists, except the dated addendum.

## ADDENDUM 1 — the objects written, the red's site (2026-12-05 10:34 PST, before any build of either)
WRunOk.lean (49 lines) and X86MainEv.lean (46 lines) are written; open_census: 0 findings over both. One rename before any build:
the start states are `s0K`, `s0W`, `s0E` (row 728's `s0Z` form), because `Brownfield.CK.sK` exists (not opened here: the
file's CK open names `cntK` only; renamed so no reader has to check). The red attempts/X86MainEvMutF.lean is the file with ONE
line changed by an anchored replacement (`diff`: the header line and :27 only), okW's fuel 608. **MV4's site: :27:69**, the
`decide +kernel` of `okW`. No prediction above moves.

## ADDENDUM 2 — bf-467 red, the fix, the red regenerated (2026-12-05 10:35 PST, before the next build and before the red)
**bf-467: `saltbuild EXIT=1`, 4 errors in both orders.** WRunOk GREEN at its first build (`okRun_sound`, `left_of_noRes` on
[propext, Quot.sound]); **`okK`, `okW`, `okE` GREEN** by `decide +kernel` (each on the three axioms; the file elaborated in 3.8 s).
The errors are all `mainV`'s: my projections assumed a flat four-way conjunction, but `closedV` is `(count ∧ writer₁) ∧ (size ∧
writer₂)` (one pair per version, as `cares_versions_x86` states it): `.1` was the PAIR (Application type mismatch :35:27), and
`.2.1` met `okW`'s table against the size function's, which the unifier tried to reduce (maximum recursion depth :36:74); the
other two are the `#check` and `#print` of the missing `mainV`. Fixed to `.1.1`, `.1.2`, `.2.1`, `.2.2` (47 lines). The red is
deleted and regenerated from the fixed file by the same anchored replacement: **MV4's site stays :27:69.** No prediction moves.
