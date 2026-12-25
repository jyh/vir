# STATUS-vir row 607: m2's VALUE through the x86 edge (the port, the typed transfer, stage 4) — predictions, pinned BEFORE any of it

Written 2026-12-02 by the 137th vir head on local branch `brownfield-layer`, after RESULTS-M2-VALUE-1 (dacee1a).
**When this file is committed:**
- no GreenUnescM2CvV1/V2, no TransferMvV and no X86MvV exists, and no build has run on any of them;
- the L2 value is GreenUnescM2V1/V2 at dacee1a, green (bf-336, bf-337);
- this commit holds two tool edits with their control (below). They are the only edits in it besides this file.

## The tool edits in this commit, and their control
- **tools/cv_port.py:** an optional `rows` key, `{output module: row text}`, for the generated header's provenance. Without it,
  cfg['row'] is used as before. Row 607 needs it because m2's value files join a config whose first output was scored under row
  600, and cfg['row'] is stamped into every output's header.
- **tools/mk_unesc_m2_cv.py:**
  - two `files` entries, GreenUnescM2V1 → GreenUnescM2CvV1 and GreenUnescM2V2 → GreenUnescM2CvV2;
  - four renames: TVm → TVmv, H9mV → H9mvV, unesc_m2_value → unesc_m2_cv_value, unesc_m2_value_hzc → unesc_m2_cv_value_hzc;
  - seven kept block lemmas: w7V, w8V, w1V, w9V0, w9Vs, w9V, w0V;
  - `rows` for the two new outputs.
- **Control, run before this commit:**
  - Before the engine edit, the four wrappers' `--check` read **13 of 13 IDENTICAL**: strlcpy 4, D6 3, adler 5, m2 1.
  - After it, the same 13 of 13. The key binds nothing it is not given.
  - After the m2 wrapper edit, `--check` reads GreenUnescM2Cv **IDENTICAL** (11,590 B), and the two new outputs MISSING.
- **The dry run (writes nothing), the source of this file's counts:**

  | output | carried | dropped | opened | prints | lines |
  |---|---|---|---|---|---|
  | GreenUnescM2Cv | 19 | 1 | 1 | 3 | 159 |
  | GreenUnescM2CvV1 | 5 | 0 | 1 | 2 | 156 |
  | GreenUnescM2CvV2 | 6 | 2 | 2 | 3 | 89 |

  - Renames fired over all files: TVm 20, H9mV 4, unesc_m2_value 2, unesc_m2_value_hzc 1. Each of the fourteen earlier renames
    fired at least once.
  - 29 carried names.

## The choice at stage 4, pinned here: (V-b) at x86
- **Taken: stage 4 states the value under (V-b),** i.e. L's four facts and U + 1 ≤ Lu, the L2 claim's own hypotheses. Its NoFaultP
  comes from the cap-var VALUE triple: `mv_noFaultPV`, mv_noFaultP's proof text after names, with `MV.unesc_m2_cv_value` for
  `MV.unesc_m2_cv_safe`. A Triple is safety and post together, so its safety half serves.
- **Not taken: hzc through the corollary.** It reuses mv_noFaultP and saves about 25 lines, but it would state at x86 the caller's
  contract where L2 proved the program's exact boundary. That drops the 261 inputs for no saving in builds.
- **What would show the choice wrong:** G needing a fact the value triple does not give. G's arguments at m2 are its typing lemmas,
  NoFaultP and SrcInRange. `mv_srcInRange_typed` takes only from's region and Lf ≤ 2^60, so it needs no change.

## The design
1. **The port.** `python3 -I tools/mk_unesc_m2_cv.py --force` regenerates GreenUnescM2Cv (byte-identical) and writes
   GreenUnescM2CvV1/V2. Unedited, they are committed before their build.
2. **`Brownfield/S2B/TransferMvV.lean`** (a NEW file; TransferMv is scored and not edited) holds **`mv_value_typed`**, which is
   uv_value_typed's text after names. Every ⟶₂ run of S2B's typed m2 instance that returns, returns `valOf vT`, and its final store
   is `(RegionAt fr Lf ff ∗ RegionAt ua Lu (put ua (allU fr ff L ++ [0]) fu))` beside the frame. It goes through MS3's three link
   lemmas (TransferMv) and s1_refines/s1_converse. No ⟶₂ lemma is new.
3. **`Brownfield/S2B/X86MvV.lean`** (NEW; X86Mv is scored and not edited) holds two things:
   - `mv_noFaultPV`;
   - **`unesc_m2_x86_value`:** X86Mv's statement with hzc replaced by (V-b)'s hypotheses, and its VRel at
     `valOf (vT)`. Its proof is ONE application of G (`S3.B.G.compile_x86_noovf`) and ONE `rw` by mv_value_typed's first conjunct.
   - `#stmt_id S3.B.G.compile_x86_noovf Brownfield.S2BX.unesc_m2_x86_value`, with the allowance.

## Predictions
| id | prediction | measured by | falsified if |
|---|---|---|---|
| MW1 | **The port is mechanical and green.** The generated CvV1 (156 lines) and CvV2 (89 lines) are byte for byte the dry run's report, committed unedited. `--check` then reads 3 of 3 IDENTICAL. Built as module target GreenUnescM2CvV2 (CvV1 comes with it), they are green at the FIRST build. `unesc_m2_cv_value` and `unesc_m2_cv_value_hzc` are on the three axioms. | the logs; `--check` | a hand edit, a second build to green, or an axiom beyond three |
| MW2 | **mv_value_typed** closes in **20–40 lines** at its first build, with uv_value_typed's proof shape: s1_refines, the link, s1_converse, the cap-var value triple, `subst`, `cases`. Its hypotheses are (V-b)'s, plus the store facts uv_value_typed takes. There is no Seg, k or size-sizing hypothesis. | the source; the log | another hypothesis, more lines, or a second build |
| MW3 | **mv_noFaultPV** is mv_noFaultP's proof text with one name changed (the triple) and the hypotheses of (V-b) in place of hzc. `diff` of the two proofs' bodies shows the triple's line and nothing else. | `diff` | any other line of difference |
| MW4 | **unesc_m2_x86_value** is green at its FIRST build: ONE application of G and ONE `rw`. `#stmt_id` reads IDENTICAL with the allowance firing ONCE. X86MvV is **60–115 lines**. Every declaration is on the three axioms. | the log | a second rewrite, a second build to green, or an allowance count other than 1 |
| MW5 | **Two reds, each one line, pinned to its line AFTER the green and BEFORE its run.** (p) **The port's boundary:** CvV2's claim hU weakened to U ≤ Lu gives ONE error, at the cv claim's second `by omega`, as RESULTS-M2-VALUE-1's red A did at L2. It is a copy of the generated file, so the same line number is predicted. (x) **The value rewrite deleted** (SX6's form) gives ONE error, at the final `exact`. There are 0 errors in mv_noFaultPV, and the mutant's `#stmt_id` still reads IDENTICAL. | the reds' logs, both orders | another count or site |
| MW6 | **Builds: 3 to green** (the port, TransferMvV, X86MvV), plus 2 reds, **5 in all, ≤ 7**. Each is `ticket P2` on committed sources. 0 library lines: no scored file changes. That covers GreenUnesc2, GreenUnescM2V1/V2, GreenUnescM2Cv, TransferMv, X86Mv, X86Gen, Stepper and StepperV, checked by `git diff --stat` from this pin. | `git diff`; the logs | more, or a library line |

**What would show this file wrong:** a row edited after the first generated output is committed, or a count above that does not
re-drive from the dry run's report.
