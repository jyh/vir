# PREDICTIONS — STATUS-vir row 722 cares_count stage 0b: the count value port onto its `--cap-var` term, closed by its one cap

Pinned 2026-12-04 by the 169th vir head on local branch `brownfield-layer`. It is pinned BEFORE the Lean file below exists in the
tree and before any build for it. Stage 0a (RESULTS-CARES-COUNT-CV0, 4/4) produced the term (TL_cares_count_mcv.lean: 11 blocks,
NO parameters, Γ₀ = [CAP_name]) and its probe (CaresCountCvProbe.lean, `eKv`). The template is this row's own cares_size_fixed
stage 0b (PREDICTIONS-CARES-SIZE-CV, 6/6), whose two engine changes (a parameterless entry; a mid-body `open`) this port reuses
with NO engine change.

## The object
- **tools/mk_cares_count_cv.py** writes GreenCaresCountCvV (namespace `Brownfield.KV`, beside the probe's `eKv`) from row 709's
  GreenCaresCountV (namespace `Brownfield.CK`, `cares_count_value`, the VULNERABLE 1.11.0 count) through tools/cv_port.py:
  - 13 named renames (tl_cares_count_mc_body→…_mcv_body, DlK→DlKv, FatK→FatKv, FatK_subst→FatKv_subst, ck_chain→kv_chain,
    ck_default→kv_default, TK→TKv, goK→goKv, goRK→goRKv, jK→jKv, eCount→eKv', eCount_eq→eKv'_eq,
    cares_count_value→cares_count_cv_value); 5 block lemmas keep their names (k10, k9, k8, k7, k1);
  - the closed instance `eKv' name := (eKv).subst 0 (.const (.cap name) : Atom₂)`; `eKv'_eq`'s right-hand side is
    tools/splice_entry_cv.py's stdout, taken whole;
  - **the default is NOT replaced:** block 10 (`return len`) has no memory op and is byte-identical in the two terms, so `dRetK`
    is the source's own, opened by name.
- **The claim:** `Brownfield.KV.cares_count_cv_value` is row 709's `cares_count_value` with `eCount name` read as `eKv' name`.
- Carried verbatim, as at cares_size_fixed: the claim's docstring says "over T's `--movechk` term". The source's `/-! ## The
  blocks -/` header precedes a `section`, which the engine's moddoc rule does not count as a carried item, so that header is
  dropped (the engine's documented rule, unchanged).

## Measured before this pin (the generator and a block splitter; no Lean; the output dumped to scratch only)
- **Dry run:** one file of 234 lines; 19 items carried (17 named and 2 `example`s); 8 not carried, 7 of them opened by name and
  SK6's `LqC` example dropped. Every rename fired: tl_cares_count_mc_body 7, DlK 2, FatK 13, FatK_subst 14, ck_chain 3,
  ck_default 2, TK 18, goK 11, goRK 2, jK 12, eCount 1, eCount_eq 1, cares_count_value 2. Mid-body opens 2, both carried.
  `#print axioms` lines 3. No `sorry`.
- **Blocks** (the scratch splitter over both terms' dispatchers): 0, 5, 9 and the default SAME; blocks 1, 2, 3, 4, 6, 7 and 8 each
  differ by ONE inserted `.letE` (the 7 loads). The source's two explicit `mopR` steps are in blocks 9 and 5 (SAME); every block
  with a load is walked by `vrunV`.
- **Sites** (derived from the dry text): `set_option` :183, eKv'_eq's DOCSTRING :184, its `rfl` :187:176 (the line is ASCII);
  the claim's jump `refine jKv (k1 …` spans :200–:201, its LAST `rfl` (jK's `ha'`) at **:201:17**.

## Predictions
| id | prediction | how it is read |
|---|---|---|
| KV1 | `kv_chain` and the length `example` (10) close by `rfl`; `kv_default` closes by `rfl` against the source's `dRetK`. | the build |
| KV2 | `eKv'_eq` closes by `rfl` on `[propext]` at most. | the build; `#print axioms` |
| KV3 | **GREEN with the SAME tactic text:** one build of `Brownfield.GreenCaresCountCvV`, `saltbuild EXIT=0`, 0 errors in both orders, no `sorry`; `cares_count_cv_value` and `k1` on the three axioms; vrunV takes each of the 7 inserted letE. 0 library lines, 0 new stepper rules, 0 edits to the source, the TL files, the steppers or the engine. | EXIT; errors; axioms; `git diff --name-only --diff-filter=MDR <this pin>..HEAD -- '*.lean' tools/` lists 0 files |
| KV4 | **Budget.** ≤ 2 builds to green (≤ 4 with the two reds), `ticket P2`, committed sources; 0 hand edits to the generated file; the port builds within 6× its source (GreenCaresCountV 1.8 s at bf-389, so ≤ 10.8 s). | the logs; `--check` |
| KV5 | **MA** (attempts/CaresCountCvMutA.lean: eKv' at `.cap (name + 1)`, one line, :181): **TWO errors, both on eKv'_eq**, at **:184:0** and **:187:176**; 0 in cares_count_cv_value. | the log |
| KV6 | **MB** (MA plus the spliced right-hand side's cap slot at `name + 1`, lines :181 and :187): eKv'_eq green and **ONE error, at :201:17**, the last `rfl` of the claim's jump; 0 in the block lemmas. | the log |

Builds, in order, each on committed sources: `bf-423 Brownfield.GreenCaresCountCvV`, `bf-424 attempts/CaresCountCvMutA.lean`,
`bf-425 attempts/CaresCountCvMutB.lean`, each `PRIO=P2 ./logged-build.sh`.

## What would show this file wrong
- a library, source, stepper or engine edit; an axiom beyond the three; a hand edit to the generated file;
- a red whose site is not the one pinned; this file edited after the Lean file exists.
