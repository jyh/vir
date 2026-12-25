# PREDICTIONS — STATUS-vir row 738, the 1.11.0 writer's stages 0a + 0b + 0c: the HARDENED cares_encode term, its plumbing and V1

Pinned 2026-12-05 by the 175th vir head on local branch `brownfield-layer`, BEFORE the objects below exist in the tree and before
any Lean for them. PRICE-HARDENED-WRITERS (+ ADDENDUM 1) prices the 1.11.0 writer's stages 0a–4a at 10–19 logs. Template: the
fixed writer (PREDICTIONS-HARDENED-FJ-0 and -1, 6/6 and 4/4). Unlike the fixed writer, the 1.11.0 writer has no separate safety
file: GreenCaresEncCv (62 lines) is the dispatcher plumbing and steps nothing, so this pin takes it with the probe and V1 (the first
file that steps). The red's site is fixed in a dated addendum after the objects exist and before the red is built.

## Measured before the pin (scratch; not predictions)
- T at the 1.11.0 writer's recorded command (`--layer --no-default --movechk --cap-var`) reprints TL_cares_encode_mcv byte for
  byte (`cmp` 0); the fixed writer's hardened print still reprints TL_cares_encode_fixed_mcvj (`cmp` 0), so T is unchanged.
- The hardened print (`--poison-join --movechk-formed`, name `tl_cares_encode_mcvj`): against the plain (names normalised) ONE line
  differs (the dispatcher body); 0 `FAULT`. tools/poison_census.py: 33 blocks (32 + default), 37 loads, 14 at −1, 14 poison
  statements in blocks 0, 1, 4, 5, 8, 9, 11, 12, 19, 20, 22, 23, 25, 27: the price's census, identical to the fixed writer's.
- The dry run of tools/mk_cares_enc_cvj.py (committed with this pin) into scratch: every rename touches only the intended tokens
  (printed); `tools/open_census.py --dry` over the three files: 0 findings.

## The objects
- **0a** `Brownfield/TL_cares_encode_mcvj.lean`, printed by T: `python3 -I tools/llvm2s1.py object-CARES/cares_encode.O0.ll --layer
  --no-default --movechk --cap-var --poison-join --movechk-formed --lean <ABSOLUTE path> --name tl_cares_encode_mcvj`;
  `Brownfield/CaresEncodeCvjProbe.lean` by tools/mk_cares_enc_cvj.py.
- **0b** `Brownfield/GreenCaresEncCvJ.lean` by the same tool: GreenCaresEncCv under asserted renames (`mcv` → `mcvj`, the probe's
  module, `EV` → `EJ`, `Ev` → `Ej`, `ev_` → `ej_`, `_ev` → `_ej`) and its header; no other edit.
- **0c** `Brownfield/GreenCaresEncCvJV1.lean` by the same tool: GreenCaresEncCvV1 (212 lines; `c8V`, the count loop, and `c19V`,
  the copy loop, on the value triple) under the same renames, `import Brownfield.S2B.StepJ`, `vrunVJ` for `vrunV` (19), `hbyte` on
  `c8V` and `c19V`, and 5 byte facts covering its 9 reads: c8V `name + p` (blocks 8, 9, 11), `name + (p + 1)` (12); c19V
  `name + p` (19, 20, 22), `name + (p + 1)` (23), `name + p'` (25).

## Predictions
| id | prediction |
|---|---|
| HE1 | The committed TL file is the scratch print byte for byte (so: one body line differs from the plain, 0 `FAULT`, 14 statements, 14 loads at −1). The three Lean objects are byte-equal to the dry run. |
| HE2 | CaresEncodeCvjProbe GREEN at its first build: `wf_ej` (`wfB 2`), `fn_ej`, `ok2_ej` and the control `wf_ej_short` (`wfB 1` false), each by `decide +kernel`, within the three axioms. |
| HE3 | GreenCaresEncCvJ GREEN at its first build with no edit but the renames: `ej_chain` (32 tested blocks and the default, by `rfl`), `ej_default`, and `eEj'_eq` by `rfl` with the plain file's spliced right-hand side unchanged (the hardened term's entry is the plain one's); `eEj'_eq` within the three axioms. |
| HE4 | GreenCaresEncCvJV1 GREEN at its first build (`saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`): `c8V` and `c19V` on the three axioms; each statement is the plain one plus `hbyte` (names normalised); `letIteT` 0 times; `vrunVJ` steps the 9 statements (no hand step). |
| HE5 | **The red** (attempts/GreenCaresEncCvJV1MutB.lean, audit): c8V's block-12 fact `hbp1` deleted: **exactly ONE error, in c8V at block 12** (`vrunVJ` stops at the statement; the next tactic meets it); the site in the addendum. |
| HE6 | Budget ≤ 3 logs at P2 (one build for all three Lean objects, one red, one spare). No file that existed before this pin is modified: `git diff --name-only --diff-filter=MDR <pin>^..HEAD -- '*.lean' tools/` lists 0. |

## What would show this file wrong
a read whose bound is not in context where the stepper meets it (the price's named risk); a hand step needed for a poison
statement; the plumbing needing an edit beyond the renames (the hardened entry differing from the plain); an axiom beyond the three;
this file edited after the objects exist, except the addendum.

## ADDENDUM 1 — the first build, the red's site (2026-12-05 12:39 PST, before the red is built)
- **bf-521** (`saltbuild EXIT=0`, target Brownfield.GreenCaresEncCvJV1, building the probe and the plumbing first): 0 errors in both
  orders, 0 `sorry`; `wf_ej`, `fn_ej`, `ok2_ej`, `wf_ej_short` and `eEj'_eq` each on [propext]; `c8V` and `c19V` on [propext,
  Classical.choice, Quot.sound]. GREEN at the first build.
- **The red** attempts/GreenCaresEncCvJV1MutB.lean: the green file with c8V's block-12 `have hbp1 …` deleted by `awk` (the line
  after the "block 12 reads" comment; `diff`: line 74 of the green only; c19V's `hbp1` is untouched). **HE5's site: :75:31**, the
  second `rfl` of the `ite_cases` after `refine goEj 12 …; vrunVJ`, by SJ3's measured rule, derived by codepoint column from the
  file. No prediction moves.
