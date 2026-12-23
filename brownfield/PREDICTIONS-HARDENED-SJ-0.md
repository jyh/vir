# PREDICTIONS — STATUS-vir row 743, sum_copy's stages 0a + 0b: the HARDENED term and its value triple

Pinned 2026-12-05 by the 175th vir head on local branch `brownfield-layer`, BEFORE the objects below exist in the tree and before
any Lean for them. PRICE-HARDENED-NEXT item 1 prices sum_copy at 5–9 logs (stages 0–4a). The red's site is fixed in a dated addendum
after the objects exist and before the red is built.

## Measured before the pin (scratch; not predictions)
- T at sum_copy's RECORDED command (`--layer --no-default --cap-var --frame-cap`, PREDICTIONS-SUMCOPY-FCV0) reprints
  TL_sum_copy_fcv byte for byte (`cmp` 0). The hardened print (`--movechk --poison-join --movechk-formed` added, name
  `tl_sum_copy_fcvj`): against the plain (names normalised) ONE line differs (the dispatcher body); `--movechk` adds nothing here
  (no moving pointer slot); 0 `FAULT`; tools/poison_census.py: 7 blocks (6 + default), 4 loads, **2 poison statements, both in
  block 4** (the source read `p[i]` and the read-back of `buf[i]`), 2 loads at −1.
- **The plain proof steps block 4 BY HAND** (GreenSumCopyFcv: `mopR`, `ldL`, `ldR`, `ite_*_rule`; 0 `vrunV`), so row 738's
  method (`vrunVJ` with byte facts) does not apply as priced; each statement takes ONE hand step, StepJ's `letIteT_rule`. Both
  reads are `f (p + (0 + i))` (the source cell, and its copy read back), and the plain loop already has `hfi := hf (p + (0 + i))`.
- **The plain claim already assumes every source cell is a byte:** `greenF … (hf : ∀ j, 0 ≤ f j ∧ f j ≤ 255)`.
- tools/mk_sumcopy_fcvj.py (committed with this pin), dry run: renames touch only the intended tokens (namespace SF → SFJ, free in
  the tree, so no plain name is redeclared); 2 `letIteT_rule` steps; 275 lines; `tools/open_census.py --dry`: 0 findings.

## The objects
- **0a** `Brownfield/TL_sum_copy_fcvj.lean` printed by T (`python3 -I tools/llvm2s1.py object/sum_copy.O0.ll --layer --no-default
  --cap-var --frame-cap --movechk --poison-join --movechk-formed --lean <ABSOLUTE path> --name tl_sum_copy_fcvj`);
  `Brownfield/SumCopyFcvjProbe.lean` by the tool.
- **0b** `Brownfield/GreenSumCopyFcvJ.lean` by the tool: GreenSumCopyFcv under the renames, StepJ imported, one `letIteT_rule` step
  (closed by `hfi`) after the source `ldL` and after the read-back `ldR`, each followed by the plain proof's simp line.

## Predictions
| id | prediction |
|---|---|
| HS1 | The committed TL file is the scratch print byte for byte; the two Lean objects are byte-equal to the dry run. |
| HS2 | SumCopyFcvjProbe GREEN at its first build: `wf_sf` (`wfB 2`), `fn_sf`, `ok2_sf` true, the controls `wf_sf_short` and `ok2_alloc` false, each within the three axioms. |
| HS3 | GreenSumCopyFcvJ GREEN at its first build (`saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`): `SFJ.greenF` on the three axioms, and **its statement is the plain `SF.greenF`'s byte for byte** (the hardening adds NO premise here: `hf` already makes every source cell a byte, unlike c-ares, where `hbyte` was new). |
| HS4 | **The red** (attempts/GreenSumCopyFcvJMutB.lean, audit): the read-back step's fact weakened to `hfi.1` alone (the `≤ 255` half dropped): **ONE error, in `loopF`, on that step's line**; its column in the addendum. |
| HS5 | Budget ≤ 3 logs at P2. `git diff --name-only --diff-filter=MDR <pin>^..HEAD -- '*.lean' tools/` lists 0. |

## What would show this file wrong
a poison statement the hand step does not meet in the place the census shows (a term shape other than `letE (ite …) …` right after
the load); a premise the hardened claim needs beyond the plain one's; an axiom beyond the three; this file edited after the objects
exist, except the addendum.
