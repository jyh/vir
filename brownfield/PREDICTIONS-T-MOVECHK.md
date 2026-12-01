# STATUS-vir row 536: T checks a moving pointer slot when it is STORED — predictions, pinned BEFORE any change to T or any proof

Written 2026-12-01 by the 118th vir head on local branch `brownfield-layer`, after the price (PRICE-T-MOVECHK, 17114e9). **When
this file is committed, T is at 17114e9's bytes, no fixture of this row exists, and no proof of this row is in the tree.** The
writer is also the builder. A non-author read is owed after scoring.

## The design, fixed here (the price's default, made exact)
- **The flag:** `translate(…, movechk=False)` and `--movechk` on the CLI. Off by default, so every term rows 530–534 proved
  stays reproducible by this same T.
- **The term:** at a store of a gep into its own MOVING slot (row 531's C1) whose new offset is o' and whose region's cap is c,
  T emits, in place of today's bare offset update,
  `ite (prim eq [o', 0]) K (letOp load [c, prim sub [o', 1]] mcN K)`,
  where K is the rest of the block exactly as today (so K appears twice) and mcN is a fresh name, never read.
  - o' = 0 takes the THEN arm: no probe, and 0 is in [0, R].
  - o' ≠ 0 probes the cell o' − 1. L2's load faults exactly when o' − 1 ∉ [0, R), that is, when o' < 0 or o' > R. That is C's
    rule (one past the end allowed) for any R ≥ 1, and st_alloc never makes R ≤ 0.
- **Why this form and not a `letE` around the probe:** the steppers (`vstep`, `vstepV`) decide an `ite` by `vomega` and step a
  load by `ld1`. They have no rule for a `letE` whose first code loads. So this form needs no new lemma, at the cost of K twice
  in the term.
- **The fixtures** are `probes/movechk/`, compiled with clang -O0 by the object's CMD.txt. Each is one function over a 16-cell
  region, where cell j holds (37j + 11) mod 256:
  - `mc_out`: `p += 20; p -= 19; return *p;` This is RESULTS-T-ADLER F1's shape: UB in C. Today it reads cell 1.
  - `mc_neg`: `p -= 1; p += 1; return *p;` Also UB in C. Today it reads cell 0.
  - `mc_edge`: `p += 16; p -= 1; return *p;` Defined in C: one past the end, then back. It reads cell 15. **This is the control
    for the boundary.**
- **The port** is a fixed sed map and nothing else. Each of GreenAdler and GreenAdlerV1–V4 is copied to an `MC`-suffixed file
  with these changes:
  - `import Brownfield.X` becomes `import Brownfield.XMC` for X in {TL_adler, GreenAdler, GreenAdlerV1, V2, V3};
  - `tl_adler` becomes `tl_adler_mc`;
  - `namespace Brownfield` becomes `namespace Brownfield.MC`, with the matching `end` and the `#print axioms` names.
  - The price's `adler_safe_mc` and `adler_value_mc` are therefore `Brownfield.MC.adler_safe` and `Brownfield.MC.adler_value`.
  - Stepper, StepperV and AdlerSpec are generic: they are imported, never copied.
- **Not in this row:** RefuteAdler and RefuteAdlerV are not ported. They show the SPEC discriminates; the spec is the same
  object. The new term's runs are checked by MC5's differential.

## Predictions
| id | prediction | measured by | falsified if | written |
|---|---|---|---|---|
| MC1 | **RED FIRST.** On T at 17114e9 (no movechk parameter, so its default term), mc_out and mc_neg are ACCEPTED and FINISH, at cell 1 and cell 0, where the row expects a FAULT: 2 DIFFER, rc 1, in every mode in which T accepts them. mc_edge finishes at cell 15 (AGREE). | `tools/check_t_movechk.py <T>` (new; it reads the expectations from this design, not from T) | either UB fixture faults on the old T, or mc_edge does not finish at cell 15 | blind |
| MC2 | On the new T with movechk, in all 8 modes: mc_out sticks at `load index fault p=0 i=19`; mc_neg sticks at `load index fault p=0 i=-2`; mc_edge finishes at cell 15. 0 DIFFER, rc 0. The selftest carries this as arm A18 and reads `0 arms failed`. | check_t_movechk.py; `llvm2s1.py --selftest` | any other outcome | blind |
| MC3 | **Flag off, byte-identical:** `diff_t_versions.py` (17114e9's T against the new T) over 28 files (today's 25 plus the 3 fixtures) × 8 modes = 224 runs: **0 differ**. Control: the C1 mutant of the new T (READ-531 F3's one-line sed) as NEW differs on the fixtures, rc 1. | the tool's population line | any run differs, or the control does not | blind |
| MC4 | **Flag on, non-moving programs byte-identical:** over every `.ll` under object/, object-ADLER/ and probes/ (probes/adler included) × 8 modes, `movechk=True` and `movechk=False` give equal results (the term, info and table, or the refusal) EXACTLY on the (file, mode) pairs whose accepted layout has no moving slot. **0 mismatches** between "differs" and "has an `off` slot". | check_t_movechk.py's census arm | a pair without a moving slot differs, or a pair with one does not | blind |
| MC5 | **adler32_z's term** (`--layer --no-default --movechk`) is ACCEPTED with today's layout. Its dispatcher bodies equal the flag-off term's in every block except EXACTLY four: tags 11, 18, 24 and 27 (while.body, do.body, while.body109, while.body180). | check_t_movechk.py's adler arm (block-by-block) | another block differs, or one of the four does not | blind |
| MC6 | **The differential:** `run_diff_adler.py --movechk` (seed 20261201) gives **403/403** agree with native. MUTANT: the new T with the probe at o' instead of o' − 1 (one-line sed) agrees on EXACTLY the inputs with len = 0, and sticks at a load fault on every input with len ≥ 1, because each such run ends a move at o' = len = R. | the tool's count; the mutant's count against the inputs' lens | anything but 403/403, or the mutant's failures are not exactly the len ≥ 1 inputs | blind |
| MC7 | **Lean, safety:** TL_adler_mc.lean (generated by the new T, `--name tl_adler_mc`) and GreenAdlerMC.lean (the sed map, nothing else) build at `saltbuild EXIT=0`. `Brownfield.MC.adler_safe` prints with adler_safe's statement (up to the term's name) on at most [propext, Classical.choice, Quot.sound]. **0 lines change** in Stepper.lean, StepperV.lean, Green.lean or AdlerSpec.lean. | the bf log; `sed -f map GreenAdler.lean \| diff - GreenAdlerMC.lean` empty; a `#check` print beside the old one | a non-sed line is needed, a library line changes, or a fourth axiom | blind |
| MC8 | **Lean, red backwards:** the MC6 mutant's term (TL_adler_mcmut.lean), proved by the same file under the same sed (namespace Brownfield.MCmut), is RED. Its erroring declarations are EXACTLY b10, b18, b23 and b26: each steps a probe block whose probe reaches R when len = L. No other declaration errors. | the bf log's errors, in both orders | another declaration errs, or one of the four does not | blind |
| MC9 | **Lean, value:** GreenAdlerV1MC … V4MC (the sed map, nothing else) build at EXIT=0. `Brownfield.MC.adler_value`, `adler_value1` and `adler_value_short` print with the old statements (up to the term's name), on the three axioms. | the bf log; the sed diff empty; the `#check` prints | a non-sed line is needed in any file, or a fourth axiom | blind |
| MC10 | At most 10 Lean builds for the row (the price said 5–15), all P2, each on committed sources, each log gated on 0 home-path hits. T's changes are no more than 25 lines of tools/llvm2s1.py, excluding the selftest arm. | the logs; `git diff --stat` | more than 10 builds, or more than 25 lines | blind |

## What would show this file wrong
A prediction scored against a fixture, a tool or a term that was not committed before its run; a sed map changed after MC7's first
build; or any figure above that does not re-drive from the committed tools.
