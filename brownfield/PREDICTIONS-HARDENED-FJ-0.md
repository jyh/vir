# PREDICTIONS — STATUS-vir row 738, the fixed writer's stages 0a + 0b: the HARDENED cares_encode_fixed term and its SAFETY triple

Pinned 2026-12-05 by the 174th vir head on local branch `brownfield-layer`, BEFORE the objects below exist in the tree and before
any Lean for them. PRICE-HARDENED-WRITERS prices the row (fixed writer, stages 0a–4a: 9–14 logs). Template: row 735's stage 0
(PREDICTIONS-HARDENED-KJ-0, 7/7). The red's site is fixed in a dated addendum after the objects exist and before the red is built.

## Measured before the pin (scratch; not predictions)
T at the fixed writer's recorded command (`--layer --no-default --movechk --cap-var`) reprints TL_cares_encode_fixed_mcv byte for
byte; the hardened print adds `--poison-join --movechk-formed`: one line differs from the plain (names normalised), 0 `FAULT`, 14
poison statements and 14 loads at −1 (tools/poison_census.py: blocks 0, 1, 4, 5, 8, 9, 11, 12, 19, 20, 22, 23, 25, 27). The dry
derivation's open census: 0 findings over the two files.

## The objects
- **0a** `Brownfield/TL_cares_encode_fixed_mcvj.lean`, printed by T: `python3 -I tools/llvm2s1.py object-CARES/cares_encode_fixed.O0.ll
  --layer --no-default --movechk --cap-var --poison-join --movechk-formed --lean <ABSOLUTE path> --name tl_cares_encode_fixed_mcvj`;
  `Brownfield/CaresEncodeFixedCvjProbe.lean` by tools/mk_cares_fixed_cvj.py (committed with this pin).
- **0b** `Brownfield/GreenCaresFixedCvJ.lean` by the same tool: GreenCaresFixedCv under asserted renames (`FV` → `FJ`, `Fv` → `Fj`,
  `fv_` → `fj_`, `mcv` → `mcvj`, the probe's module, `cares_fixed_cv_safe` → `cares_fixed_cvj_safe`), `vrunVJ` for `vrunV` (37),
  `import Brownfield.S2B.StepJ`, `hbyte` on d0, d4, d8, d19, d27 and the claim (passed at all 7 calls), and 11 byte facts covering
  the 14 reads: d27 `name + p`; d19 `name + p` (blocks 19, 20, 22), `name + (p + 1)` (23), `name + p'` (25); d8 `name + p` (8, 9,
  11), `name + (p + 1)` (12); d4 `name + m` (4, 5); d0 `name + (0 + 0)` AND `name` (0), `name + (0 + 1)` AND `name + 1` (1): two
  forms where the stepper's simp may rewrite a constant offset (bf-495 measured `name + 0` rewritten to `name`).

## Predictions
| id | prediction |
|---|---|
| HF1 | The committed TL file is the scratch print byte for byte (so: one body line differs from the plain, 0 `FAULT`, 14 statements, 14 loads at −1). |
| HF2 | CaresEncodeFixedCvjProbe GREEN at its first build: `wf_fj` (`wfB 2`), `fn_fj`, `ok2_fj` and the control `wf_fj_short` (`wfB 1` false), each by `decide +kernel`, within the three axioms. |
| HF3 | GreenCaresFixedCvJ GREEN within the budget (`saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`): `cares_fixed_cvj_safe` has exactly the plain claim's hypotheses plus `hbyte`, on the three axioms; `vrunVJ` steps all 14 statements (no hand step). |
| HF4 | At GreenCaresFixedCvJ's FIRST build, no error at a read whose address is a variable (`p`, `p + 1`, `p'`, `m`); any error is at block 0 or 1 (a constant offset's form) or a heartbeat limit (d19 steps five statements and d8 four in one declaration each: the named risk). |
| HF5 | **The red** (attempts/GreenCaresFixedCvJMutB.lean, audit): the green file with d19's block-23 fact `hbp1` deleted: **exactly ONE error, in d19 at block 23** (`vrunVJ` stops at the statement; the next tactic meets it); the site in the addendum. |
| HF6 | Budget ≤ 6 logs at P2. No file that existed before this pin is modified: `git diff --name-only --diff-filter=MDR <pin>^..HEAD -- '*.lean' tools/` lists 0. |

## What would show this file wrong
a read whose bound is not in context where the stepper meets it (the price's named risk: then a fact becomes a lemma argument); a
hand step needed for a poison statement; an axiom beyond the three; this file edited after the objects exist, except the addendum.

## ADDENDUM 1 — the first build, the red's site (2026-12-05 12:16 PST, before the red is built)
- **bf-507** (`saltbuild EXIT=0`): 0 errors in both orders, 0 `sorry`; CaresEncodeFixedCvjProbe's four checks each on [propext];
  `d4` and `cares_fixed_cvj_safe` on [propext, Classical.choice, Quot.sound]; `eFj'_eq` on [propext]. GREEN at the first build.
- **The red** attempts/GreenCaresFixedCvJMutB.lean: the green file with d19's block-23 `have hbp1 …` deleted by `awk` (the line
  after the "block 23 reads" comment; `diff`: line 153 of the green only; d8's `hbp1` is untouched). **HF5's site: :154:31**, the
  second `rfl` of the `ite_cases` after `refine goFj 23 …; vrunVJ`, by SJ3's measured rule, derived by codepoint column from the
  file. No prediction moves.
