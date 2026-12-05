# PREDICTIONS — STATUS-vir row 745, D6's stages 0a–0d: the HARDENED sudo FIXED loop's term, its SAFETY triple and its VALUE

Pinned 2026-12-05 by the 177th vir head on local branch `brownfield-layer`, BEFORE the objects below exist in the tree and before
any Lean for them. PRICE-HARDENED-NEXT item 2 prices the row (the sudo trio hardened and its version theorem: 25–45 logs).
Template: row 738's fixed-writer stage 0 (PREDICTIONS-HARDENED-FJ-0, 6/6), whose plain source was itself built on D6's template.
The red's site is fixed in a dated addendum after the objects exist and before the red is built.

## Measured before the pin (scratch; not predictions)
- **T controls.** At each program's recorded command (`--layer --no-default --movechk --cap-var`, PREDICTIONS-SUDO-D6-CV0,
  -SUDO-P1-CV0, -M2-CV0), T reprints TL_unesc_packed_fixed_mcv, TL_unesc_packed_mcv and TL_unesc_m2_mcv byte for byte (`cmp`).
- **The hardened prints** (`--poison-join --movechk-formed` added), token-diffed against the plain (a seat card;
  `.store` / `.load` / `.letE` / `.letOp` counted in each file) and censused per block (tools/poison_census.py):

  | program (object-SUDO) | T blocks | stores plain → hard | loads plain → hard | statements | blocks holding them |
  |---|---|---|---|---|---|
  | unescape_packed_fixed (D6, family Uv) | 19 | 8 → 8 | 15 → 23 | **8** | 3, 4, 5, 6, 7, 8, 12 (two) |
  | unescape_packed (p1, family Up) | 13 | 8 → 8 | 14 → 21 | **7** | 3, 4, 5, 6, 7, 9 (two) |
  | unescape_one_m2 (family Mv) | 10 | 10 → 10 | 15 → 23 | **8** | 1, 2, 3, 4, 5, 6, 8 (two) |

  **No store is added in any of the three** (T's ACCEPTED lines read `arrays=[]`: no frame array, so no poison fill, the miss
  row 743 paid for). Each statement adds one `.letOp` (its probe load at −1) and two `.letE`; nothing else moves. The block
  holding "two" holds ONE read in each arm of a pointer test (`o + 1 = 0`), both at the same offset (scratch block_print.py on
  D6's block 12). The price's per-program figures (12 / 9 / 18 blocks; 20 / 20 / 23 loads) are the tagged blocks only; the
  defaults hold 1 (p1) and 3 (m2) more loads. 0 `FAULT` in every print.
- **The dry derivation** (tools/mk_unesc_d6_cvj.py into scratch, committed with this pin): every rename prints the tokens it
  touches and no plain name survives (asserted); every edit anchor at its stated count. tools/open_census.py over the four dry
  files: **0 findings** (its LIMIT here: V1's multi-line `open Brownfield.SU (…)` is read as whole opens, so V1's named opens
  are not checked by it; they are the plain V1's, unchanged); its REDECLARED arm (a declared full name declared elsewhere) read
  0 over all four. The new tokens `Brownfield.UJ`, `FatUj`, `TUj`, `eUj`, `uj_chain`, `unesc_packed_cvj`, `GreenUnescD6CvJ`,
  `UnescD6CvjProbe`, `tl_unesc_packed_fixed_mcvj` each occur 0 times in the tree (`git grep -w -F`, .lean and .py).

## The price, re-measured (no figure below is a prediction)
The plain chain per program, from the tree: D6 = 3 L2 files (GreenUnescD6Cv 228 lines, V1 161, V2 171) + TypedUv, StaticsUv,
EnvUv, TransferUv, SrcUv (269), SrcTypedUv, InstUv, X86Uv; p1 = 1 L2 file (GreenUnescD6P1CvV 299) + TypedUp … SrcUp (221) … X86Up;
m2 = 3 L2 files (GreenUnescM2Cv 159, V1 156, V2 89) + TypedMv … SrcMv (190) … X86Mv, TransferMvV, X86MvV; the version theorem
Item5X86Up (unesc_x86_vT, unesc_item5_x86); the witnesses X86WitUn (299 lines, three terms). Stage census by the c-ares rows'
measured costs: D6 5–11 logs, p1 5–10, the version theorem 1–3, m2 5–11, witnesses + main sides + the list 3–6: **19–41, inside
the price (25–45); it stands.** Order: D6 (the shipped fix) → p1 → the version theorem over both → m2 → witnesses and main sides →
the hardened list regenerated. Not planned: a twin of `unesc_x86_of_gen` (the hardened list's c-ares rows carry none).

## The objects (this pin)
- **0a** `Brownfield/TL_unesc_packed_fixed_mcvj.lean`, printed by T: `python3 -I tools/llvm2s1.py object-SUDO/unescape_packed_fixed.O0.ll
  --layer --no-default --movechk --cap-var --poison-join --movechk-formed --lean <ABSOLUTE path> --name tl_unesc_packed_fixed_mcvj`;
  `Brownfield/UnescD6CvjProbe.lean` by tools/mk_unesc_d6_cvj.py.
- **0b** `Brownfield/GreenUnescD6CvJ.lean` by the same tool: GreenUnescD6Cv under asserted renames (`UV` → `UJ`, `Uv` → `Uj`,
  `uv_`/`_uv` → `uj_`/`_uj`, `mcv` → `mcvj`, the probe's module, `unesc_packed_cv_` → `unesc_packed_cvj_`), `vrunVJ` for
  `vrunV` (23), `import Brownfield.S2B.StepJ`, `hbyte` (∀ j, 0 ≤ j → j < Lf → ff (fr + j) a byte) on d0, d1, d3, d10 and the
  claim (passed at all 5 calls), and 4 byte facts covering the 8 statements: d3 `fr + o` (block 3), `fr + (o + 0)` (block 4, beside
  `fr + o`: the two forms the stepper may meet), `fr + (o + 1)` (blocks 5–8); d10 `fr + o` (block 12, both arms).
- **0c** `Brownfield/GreenUnescD6CvJV1.lean`: GreenUnescD6CvV1 the same way; `hbyte` on d3V and d10V (passed at d3V's 2 calls of
  d10V); 4 facts at the same addresses (d3V's `fr + (o + 1)` bound from o < z < Lf).
- **0d** `Brownfield/GreenUnescD6CvJV2.lean`: GreenUnescD6CvV2 the same way; `hbyte` on d1V, d0V and the claim (3 calls); no fact
  (its blocks 0, 1, 2, 11, 13–17 read nothing).

## Predictions
| id | prediction |
|---|---|
| HU1 | The committed TL file is the scratch print byte for byte (so: 8 statements, 23 loads, 8 stores, 0 `FAULT`). |
| HU2 | UnescD6CvjProbe GREEN at its first build: `wf_uj` (`wfB 2`), `fn_uj`, `ok2_uj` and the control `wf_uj_short` (`wfB 1` false), each by `decide +kernel`, within the three axioms. |
| HU3 | GreenUnescD6CvJ GREEN at its first build (`saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`): `unesc_packed_cvj_safe` has exactly the plain claim's hypotheses plus `hbyte`, on the three axioms; `vrunVJ` steps all 8 statements (no hand step). |
| HU4 | GreenUnescD6CvJV1 GREEN at the same build; `d3V`, `d10V` within the three axioms. |
| HU5 | GreenUnescD6CvJV2 GREEN at the same build: `unesc_packed_cvj_value` = the plain value claim's hypotheses plus `hbyte`, the same conclusion, on the three axioms. ONE build (`Brownfield.GreenUnescD6CvJV2`, which imports the other three) is the first build of all four files. |
| HU6 | At that first build, no error at a read whose offset is a variable form already in context (`fr + o`, `fr + (o + 1)`); any error is at block 4's `o + 0` form or a heartbeat limit (d3 and d3V each step six statements in one declaration: the named risk). |
| HU7 | **The red** (attempts/GreenUnescD6CvJMutB.lean, audit): the green safety file with d3's fact `hbo1` deleted: **exactly ONE error, in d3, at block 5** (`vrunVJ` stops at the statement it cannot close; the next tactic meets it; blocks 6–8 are never reached); the site in the addendum. |
| HU8 | Budget ≤ 4 logs at P2 for this pin (the green build, the red, two spare). No file that existed before this pin is modified: `git diff --name-only --diff-filter=MDR <pin>^..HEAD -- '*.lean' tools/` lists 0. |

## What would show this file wrong
a read whose bound is not in context where the stepper meets it (then a fact moves or becomes a lemma argument); a hand step
needed for a poison statement; an axiom beyond the three; this file edited after the objects exist, except the addendum.

## ADDENDUM 1 — the first build, the red's site (2026-12-05 15:30 PST, before the red is built)
- **bf-580** (`saltbuild EXIT=0`, ~20 s, queue idle): 0 errors in both orders, 0 `sorry`; all four modules built (UnescD6CvjProbe
  1.1 s, GreenUnescD6CvJ 3.7 s, V1 3.5 s, V2 2.3 s); the probe's four checks each on [propext]; `eUj'_eq` on [propext]; `d1`,
  `unesc_packed_cvj_safe`, `d10V`, `d3V`, `d1V`, `unesc_packed_cvj_value` on [propext, Classical.choice, Quot.sound]. GREEN at the
  first build. V2's two linter warnings (`tac1 <;> tac2`, :91:23 and :97:23) are the plain V2's tactic text, unchanged.
- **The red** attempts/GreenUnescD6CvJMutB.lean: the green safety file with d3's `have hbo1 …` deleted by `awk` (one line;
  `diff`: line 147 of the green only; V1's `hbo1` is in another file and untouched). **HU7's site: :154:29**, the second `rfl` of
  the `ite_cases` after `refine goUj 5 …; vrunVJ`, by the rule FJ-0's red measured (bf-508 at :154:31, re-derived here from its
  file: the second `rfl` of that line's `ite_cases` is column 31), derived by codepoint column from the red file. No prediction
  moves.
