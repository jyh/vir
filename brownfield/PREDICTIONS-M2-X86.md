# PREDICTIONS — STATUS-vir row 600, stage 4: m2 through the x86 edge, by G, arm (S): safety only, NO value rewrite

Pinned 2026-12-02 by the 136th vir head on local branch `brownfield-layer`, BEFORE X86Mv.lean exists and before any build for it.

**State of the earlier stages at this pin:** stages 0a, 0b, 1 and 2 are green (RESULTS-M2-CV0, -CV, -TYPED, -STATICS). Stage 3
is pinned (PREDICTIONS-M2-SRC, 78a669a) and RED at one site: bf-328, y9R's `t ≠ 0` arm, a simp heartbeat timeout. A probe is
running (bf-330). This pin is CONDITIONAL on stage 3 going green with its pinned statement unchanged. X86Mv imports SrcTypedMv, so a
stage-3 red reds this stage at its import. Its build fires only after stage 3 reads green.

## The object
**`Brownfield/S2B/X86Mv.lean`** (namespace `Brownfield.S2BX`) imports X86Gen, EnvMv, SrcTypedMv, TransferMv, NoStick and StmtId.
- **`mv_noFaultP`:** S3's NoFaultP for m2's typed instance `instL 0 [cap fr, cap ua] (eTyM size)`, from stage 0b's
  `MV.unesc_m2_cv_safe` through the common IR program (`mv_lowerT_link`), with D6's `uv_noFaultP` proof text after names. Its
  hypotheses are unesc_m2_cv_safe's: the precondition and the CALLER's sizing `hzc` (a zero byte of from at some k with
  k + 1 ≤ Lu).
- **`unesc_m2_x86`:** every terminating ⟶₂ run of the typed instance is matched, at some x86 step count, by an x86 state
  R3-related to a word run that ends `done` with `VRel … mvTr (valOf w) ws`, or it takes S3's resource exit. The proof is ONE
  application of G (`S3.B.G.compile_x86_noovf`) with **no rewrite**. Arm (S) carries no value, so G's `valOf w` stands: the
  theorem says the compiled code does not fault and returns what the source returns, never WHAT that is (SURVEY-S2B-FIFTH
  Addendum 1, what (S) gives up).
- Then `#stmt_id S3.B.G.compile_x86_noovf Brownfield.S2BX.unesc_m2_x86 noallow`, in the same file. This is the first PROGRAM
  checked with `noallow`; its one earlier use is G against itself (StmtIdChecks :19).
- **tools/mk_m2_x86_red.py** is committed with the file. It writes the red, attempts/X86MvMutZ.lean: X86Mv with the caller's sizing
  weakened from `k + 1 ≤ (Lu : Int)` to `k ≤ (Lu : Int)` in BOTH of its occurrences (mv_noFaultP's and unesc_m2_x86's
  statements). That is the CVE's off-by-one, a false contract (with a zero at k = Lu, the trailing `' '` is written at
  user_args[Lu]).

## Predictions
| id | prediction |
|---|---|
| MX1 | `mv_noFaultP` is GREEN on the three axioms, with uv_noFaultP's proof text after names (unesc_m2_cv_safe for unesc_packed_cv_safe, the three mv_ links). |
| MX2 | **`unesc_m2_x86` is PROVED** on the three axioms by ONE application of G and NO rewrite. There is no new S3, chain or composition lemma. G's arguments are: stage 1's `mv_typedB`, `mv_wfB`, `mv_fnOk`; stage 2's `mv_ok2 size hszR`, `mv_hlen`, `mv_good`, `mv_hT` and `envRel_cap2 hfR huR` (from's cap first); `loader_ok`; `mv_noFaultP`; and stage 3's `mv_srcInRange_typed` with `Lf ≤ 2^60` from `Placed` (as unesc_x86_of_gen). |
| MX3 | **Its program hypotheses are exactly `inRange size` (for ok2's one ofInt), the caller's sizing `hzc`, the precondition, and the two region lookups.** There is NO hypothesis on user_args's contents, none on size's value beyond inRange, and no zero-byte bound beyond hzc. The rest are G's x86-side premises, as in unesc_x86. |
| MX4 | **`#stmt_id … noallow` passes**: unesc_m2_x86's statement IS G's at m2's arguments with NO change. The allowance count is 0. |
| MX5 | **Budget:** X86Mv ≤ 90 lines. ≤ 2 builds to green at P2 on committed sources (≤ 3 counting the red). 0 edits to existing files. |
| MX6 | **The pinned red** (attempts/X86MvMutZ.lean, audit mode) gives **ONE error, at mv_noFaultP**: its application of `unesc_m2_cv_safe` receives `k ≤ Lu` where `k + 1 ≤ Lu` is required. unesc_m2_x86 passes its own (equally weakened) hzc on unchanged, so it has 0 errors. |

## What would show this file wrong
- a lemma about m2's run, chain or x86 composition beyond mv_noFaultP;
- a rewrite in unesc_m2_x86, or a hypothesis about user_args's contents;
- an axiom beyond the three;
- `#stmt_id … noallow` failing (a difference from G that I did not see);
- the red at a second declaration, or green;
- this file edited after X86Mv.lean exists, except a dated addendum for stage 3's outcome.
