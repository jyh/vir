# STATUS-vir row 569: the rest of SURVEY-S2B-TYPING §4 part (i) — S2's end-to-end refinement over TypingB, by renames alone. Predictions pinned before any file of it

Written 2026-12-01 by the 126th vir head on local branch `brownfield-layer`, after row 568 (RESULTS-S2B-PROBE 93c0a08: Sim2's
`sim2_step` over TypingB with 0 proof edits). **When this file is committed:** no generator and no Lean exist for this row.

## The object
compiler/VIRC's import chain above Sim2, up to the source-level refinement: S2 (imports Sim2), NoOvf (S2), Compose (S2) and NoOvfSrc
(NoOvf, Compose). Driver, the next link, holds the one-cap specialisation and belongs to part (iii). tools/mk_s2b_chain.py writes
S2B, NoOvfB, ComposeB and NoOvfSrcB in Brownfield/S2B/. In each file it renames exactly the names that file holds, from
{`HasTypeA₂`, `HasTypeL₂`, `HasType₂`, `inferA_sound`, `inferT_sound`}. It re-points the four imports `VIRC.Sim2|S2|NoOvf|Compose`
to their B copies, and appends one `#print axioms` line. Census at this commit: `Mask`, `Split` and `hasCap` occur 0 times in all
four, and the per-file counts are S2 T2=2; NoOvf A2=9 L2=2 T2=2 iA=5; Compose T2=2; NoOvfSrc T2=2.

## Predictions
| id | prediction |
|---|---|
| SC1 | **The generator applies only what is named.** It refuses if any old name or any old `VIRC.` import of the chain survives in an output. With the renames and imports undone, each output differs from its source in its header and its appended axioms line only. |
| SC2 | **All four are GREEN with 0 proof edits:** `saltbuild EXIT=0`, 0 errors in both orders, no `sorry`. `s2_converse`, `s2_refines_noovf`, `compile_converse` and `compile_refines_noovf` (the B copies, namespace VIRC) each print only `propext`, `Classical.choice` and `Quot.sound`. |
| SC3 | **Budget:** ≤ 3 builds. Any proof edit is the finding: its count is part (i)'s real rate, and it goes into the generator as a named per-site patch. |

**What would show this file wrong:** a red at a site that used a ⊢₂-only fact by unfolding; a statement whose hypotheses name a
weakened definition (a typing hypothesis that became vacuous would make a green meaningless, so the four statements' typing
hypotheses are read and quoted in the results); a row edited after the generator ran.
