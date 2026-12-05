# PREDICTIONS — STATUS-vir row 745, p1's stages 0a + 0b: the HARDENED sudo VULNERABLE loop's term and its VALUE on the domain

Pinned 2026-12-05 by the 177th vir head on local branch `brownfield-layer`, BEFORE the objects below exist in the tree and before
any Lean for them. After D6 hardened through x86 (RESULTS-HARDENED-UJ-0..3). Template: D6's stage 0 (PREDICTIONS-HARDENED-UJ-0,
8/8). p1 (1.9.5p1's loop) has ONE plain L2 file, GreenUnescD6P1CvV: its value on the NoBug domain (row 705's IL1). The red's site is
fixed in a dated addendum after the objects exist and before the red is built.

## Measured before the pin (scratch; not predictions)
- T at p1's recorded command reprints TL_unesc_packed_mcv byte for byte; the hardened print (`--poison-join --movechk-formed`
  added) has 7 poison statements (blocks 3, 4, 5, 6, 7 and two in block 9, one in each arm of its `o + 1 = 0` test), 21 loads
  (14 plain), 8 stores (8 plain), 0 `FAULT` (UJ-0's measured section).
- tools/mk_unesc_p1_cvj.py (committed with this pin) renames by TOKEN (`(?<![a-z])up(?![a-z])` → `upj`, `Up(?![a-z])` → `Upj`,
  `(?<![A-Z])UP(?![A-Z])` → `UPJ`, and the module and claim names), because `lookup`, `tuple` and `Function.update_apply` occur in
  the chain; its dry run renamed 13 tokens in the probe and 21 in the value file, all identifiers, none twice (asserted); every
  edit anchor at its stated count. tools/open_census.py over the two dry files: 0 findings. `Brownfield.UPJ`, `FatUpj`, `TVupj`,
  `upj_chain`, `unesc_packed_p1_cvj_value`, `GreenUnescD6P1CvJV`, `UnescD6P1CvjProbe`, `tl_unesc_packed_mcvj` occur 0 times.

## The objects
- **0a** `Brownfield/TL_unesc_packed_mcvj.lean`, printed by T: `python3 -I tools/llvm2s1.py object-SUDO/unescape_packed.O0.ll
  --layer --no-default --movechk --cap-var --poison-join --movechk-formed --lean <ABSOLUTE path> --name tl_unesc_packed_mcvj`;
  `Brownfield/UnescD6P1CvjProbe.lean` by the tool.
- **0b** `Brownfield/GreenUnescD6P1CvJV.lean` by the tool: `vrunVJ` for `vrunV` (16), `import Brownfield.S2B.StepJ`, `hbyte` on d9V,
  d3V, d1V, d0V and the claim (passed at 5 calls), and 4 byte facts covering the 7 statements: d3V `fr + o` (block 3), `fr + (o + 0)`
  (block 4, beside `fr + o`), `fr + (o + 1)` (blocks 5–7; o < z < Lf); d9V `fr + o` (block 9, both arms).

## Predictions
| id | prediction |
|---|---|
| HP1 | The committed TL file is the scratch print byte for byte (so: 7 statements, 21 loads, 8 stores, 0 `FAULT`). |
| HP2 | UnescD6P1CvjProbe GREEN at its first build: `wf_upj` (`wfB 2`), `fn_upj`, `ok2_upj` and the control `wf_upj_short` (`wfB 1` false), each by `decide +kernel`, within the three axioms. |
| HP3 | GreenUnescD6P1CvJV GREEN at its first build (`saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`): `unesc_packed_p1_cvj_value`'s statement = the plain claim's plus the `hbyte` binder (the name aside), on the three axioms; `vrunVJ` steps all 7 statements (no hand step). |
| HP4 | At that first build, no error at a read whose offset is a variable form already in context; any error is at block 4's `o + 0` form or a heartbeat limit (d3V steps five statements in one declaration; d9V's block holds a statement in each arm, the shape that cost UJ-2's `y12R` a budget in range, not at L2). |
| HP5 | **The red** (attempts/GreenUnescD6P1CvJVMutB.lean, audit): the green file with d3V's fact `hbo1` deleted: **exactly ONE error, in d3V, at block 5** (`vrunVJ` stops at the statement; the next tactic meets it); the site in the addendum. |
| HP6 | Budget ≤ 4 logs at P2. `git diff --name-only --diff-filter=MDR <pin>^..HEAD -- '*.lean' brownfield/tools/` lists 0. |

## What would show this file wrong
a read whose bound is not in context where the stepper meets it (p1 reads from[o + 1] after a backslash with no `from[1] != 0`
test: the bound comes from o < z, which the plain proof already derives); a hand step; an axiom beyond the three; this file edited
after the objects exist, except the addendum.

## ADDENDUM 1 — the first build, the red's site (2026-12-05 15:47 PST, before the red is built)
- **bf-590** (target GreenUnescD6P1CvJV): `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`; UnescD6P1CvjProbe 1.1 s,
  GreenUnescD6P1CvJV 3.3 s; the probe's four checks and `eUpj'_eq` on [propext]; `d3V`, `d1V`, `unesc_packed_p1_cvj_value` on
  [propext, Classical.choice, Quot.sound]. GREEN at the first build. The claim's statement against the plain one (scratch
  stmt_diff.py): the name and one inserted `hbyte` binder. Its two linter warnings (`tac1 <;> tac2`, :79:23, :85:23) are the plain
  file's tactic text, unchanged.
- **The red** attempts/GreenUnescD6P1CvJVMutB.lean: the green file with d3V's `have hbo1 …` deleted by `awk` (one line; `diff`:
  line 148 of the green only). **HP5's site: :191:29**, the second `rfl` of the `ite_cases` after `refine goUpj 5 …; vrunVJ`, by the
  rule UJ-0's red measured (bf-581 at :154:29), derived by codepoint column from the red file. No prediction moves.
