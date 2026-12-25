# PREDICTIONS — STATUS-vir row 735 stages 0a + 0b: the HARDENED cares_count term and its VALUE triple

Pinned 2026-12-05 11:4x PST by the 174th vir head on local branch `brownfield-layer` (parent cda9309), BEFORE the objects below
exist in the tree and before any Lean for them. PRICE-HARDENED-COUNT prices the row (its step 2: 10–16 logs); this pin covers
0a + 0b. The red's site is fixed in a dated addendum after the objects are written and before the red is built; the predictions
here do not move.

## Measured before the pin (in scratch; these are not predictions)
- T at its recorded command for the plain count (PREDICTIONS-CARES-COUNT-CV0) reprints TL_cares_count_mcv.lean byte for byte
  (`cmp` 0), so the hardened print is that command plus `--poison-join` and the name.
- **The hardened term has FIVE poison statements, not the price's seven.** A per-block census of the dispatcher chain (a scratch
  parser over the term): blocks 1, 2, 3, 7 and 8 each have one data read and one poison statement; blocks 4 and 6 each have one
  load, movechk's probe of the moved pointer, whose value is unused, and no poison statement. Loads: 12 = 7 + 5 at −1. The price
  counted `letOp .load` (7) and assumed each gains a statement; the probes do not (PRICE-HARDENED-COUNT ADDENDUM 1).
- The read offsets: blocks 1 and 2 at `p`; block 3 at `p + 1`; block 7 at `0`; block 8 at `p + -1` (p = z there).
- The dry objects (written by the derivation below into scratch): tools/open_census.py `--dry` reads 0 findings over both files.

## The objects
- **0a** `Brownfield/TL_cares_count_mcvj.lean`, printed by T: `python3 -I tools/llvm2s1.py object-CARES/cares_count.O0.ll --layer
  --no-default --movechk --cap-var --poison-join --lean <ABSOLUTE path> --name tl_cares_count_mcvj`;
  `Brownfield/CaresCountCvjProbe.lean`: CaresCountCvProbe.lean under asserted renames (`mcv` → `mcvj`, `KV` → `KJ`, `Kv` → `Kj`,
  `kv_` → `kj_`, `_kv` → `_kj`; the set of tokens each rename touches is asserted, the `TL_` import included: HZ2's miss) and one
  header edit.
- **0b** `Brownfield/GreenCaresCountCvJ.lean`: GreenCaresCountCvV.lean under the same renames plus `CaresCountCvProbe` →
  `CaresCountCvjProbe` and `cares_count_cv_value` → `cares_count_cvj_value`, then by hand: `import Brownfield.S2B.StepJ`; every
  `vrunV` → `vrunVJ` (11); the byte premise `hbyte : ∀ j, 0 ≤ j → j < (Ln : Int) → 0 ≤ fn (name + j) ∧ fn (name + j) ≤ 255` on
  k7, k8, k1 and the claim; the byte facts in context before each read: `name + p` (blocks 1 and 2), `name + (p + 1)` (block 3),
  `name + 0` AND `name` (block 7), `name + (z - 1)` AND `name + (z + -1)` (block 8): two forms where the stepper's simp may
  rewrite the address before omega reads it; the closed example at `\.` gets `hbyte` by `decide` over j ∈ {0, 1, 2}.
  No step is written for any poison statement. The derivation is one script whose every rename and edit asserts its count.

## Predictions
| id | prediction |
|---|---|
| HK1 | The committed TL file differs from TL_cares_count_mcv.lean, names normalised, in ONE line (the dispatcher body), with 0 `FAULT` constants, 5 poison statements (blocks 1, 2, 3, 7, 8) and 5 loads at −1: the scratch print, byte for byte. |
| HK2 | CaresCountCvjProbe GREEN at its first build: `wf_kj`, `fn_kj`, `ok2_kj` and the control `wf_kj_short` (wfB 0 is false), each by `decide +kernel`, within [propext, Classical.choice, Quot.sound]. |
| HK3 | GreenCaresCountCvJ GREEN within the budget (`saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`): `cares_count_cvj_value` has exactly the plain claim's hypotheses plus `hbyte`, on the three axioms; `vrunVJ` steps all five poison statements (no hand step in the file). |
| HK4 | At GreenCaresCountCvJ's FIRST build, no error at blocks 1, 2 or 3 (their addresses are the plain `p` and `p + 1`); any error there is at block 7 or 8 (the address forms not readable before a build) or a heartbeat limit in k1 (three statements more in one declaration). |
| HK5 | The closed example at `\.` elaborates (no error at it): `hbyte` holds at a real input. |
| HK6 | **The red** (attempts/GreenCaresCountCvJMutB.lean, audit mode): the green file with block 3's byte fact `hbp1` removed: **exactly ONE error, in k1 at block 3** (`vrunVJ` stops at the statement and the next tactic meets it); the site in the addendum. |
| HK7 | Budget ≤ 6 logs at P2. No file that existed before this pin is modified: `git diff --name-only --diff-filter=MDR <pin>^..HEAD -- '*.lean' tools/` lists 0. |

## What would show this file wrong
a hardened term that differs from the plain one anywhere but the five statements and the names; a value proof that needs a hand
step for a poison statement, or a fact `hbyte` does not give; a premise no real input satisfies; an axiom beyond the three; this
file edited after the objects exist, except the dated addendum.

## ADDENDUM 1 — the first build, the red's site (2026-12-05 11:42 PST, before the red is built)
- **bf-493** (`saltbuild EXIT=0`): 0 errors in both orders, 0 `sorry`; CaresCountCvjProbe's four checks each on [propext];
  `k1` and `cares_count_cvj_value` on [propext, Classical.choice, Quot.sound]; `eKj'_eq` on [propext].
- **The red** attempts/GreenCaresCountCvJMutB.lean: the green file with `have hbp1 …` deleted by `sed` (`diff`: line 157 of the
  green only). **HK6's site: :158:29**, the second `rfl` of block 3's `refine ite_cases rfl rfl …` (the line after `refine goKj 3
  …; vrunVJ`), by SJ3's measured rule (bf-492 fired at the second `rfl` of the same `ite_cases` line, :36:25, when `vrunVJ`
  stopped at the statement). No prediction above moves.
