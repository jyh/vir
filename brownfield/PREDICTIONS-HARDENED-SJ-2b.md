# PREDICTIONS — STATUS-vir row 743, sum_copy's stage 3 REDONE (SJ-2b): the jumps after the fill name the fill's last store

Pinned 2026-12-05 by the 175th vir head on local branch `brownfield-layer`, BEFORE the regenerated object exists and before any Lean
for it. SJ-2 (RESULTS-HARDENED-SJ-2) was RED at bf-548 for one cause, read from the log: y0R's two jumps named the entry store.

## What changed (tools/mk_sumcopy_fcvj_s3.py, edited and committed with this pin; the dry run's `diff` against SJ-2's SrcSfj: 4 lines)
`rename_i σf hσf` after the 32 fill steps (the last store step's store and its `σf.R = R` fact), and `σf hσf` in place of `σ hσ`
in y0R's two `exact jF (y1R …)` / `(y2R …)` lines. SrcTypedSfj regenerates byte-identical. The dry run's open census: 17 REDECLARED,
every one against the SrcSfj.lean this pin replaces; no other finding.

## Predictions
| id | prediction |
|---|---|
| SX1 | SrcSfj, regenerated in place, byte-equal to the dry run; SrcTypedSfj unchanged. |
| SX2 | GREEN at the first build: `SRCSFJ.sfj_srcInRange`'s statement is the plain `sf_srcInRange`'s with the names mapped (the hardening adds no premise to the in-range claim), `sfj_srcInRange_typed` likewise; every printed axiom set within the three; 0 `sorry`. |
| SX3 | **The red** (attempts/SrcSfjMutF.lean, audit): y0R with 31 fill steps (one store unstepped): **ONE error, `Application type mismatch`, at the `rfl` of y0R's `refine srcR_mop (vs := [b32 16, b32 n]) …`** (bf-543 measured this shape at that `rfl`); line and column in the addendum. |
| SX4 | ≤ 2 logs for this pin (row 743's stage 3 then 3 with bf-548). `git diff --name-only --diff-filter=MDR <pin>^..HEAD -- '*.lean' tools/` lists exactly tools/mk_sumcopy_fcvj_s3.py (this pin's own commit) and Brownfield/S2B/SrcSfj.lean (the regenerated object). |

## What would show this file wrong
a second cause behind bf-548's two errors (the fix leaves an error); a premise the in-range claim needs; an axiom beyond the three;
this file edited after the object exists, except the addendum.
