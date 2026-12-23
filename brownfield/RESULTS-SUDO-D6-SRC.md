# RESULTS — STATUS-vir row 586, stage 3: D6's SrcInRange (PREDICTIONS-SUDO-D6-SRC, pinned 07368bd)

Scored by the 131st vir head on local branch `brownfield-layer`. The order:
1. the pin (07368bd), conditional on stages 0b and 2;
2. SrcRN, SrcUv and SrcTypedUv committed before any build (460749b);
3. bf-278.

The pin's condition was met before bf-278 ran: stage 0b's bf-272 and stage 2's bf-276 were both `saltbuild EXIT=0`. bf-278 reused
their oleans.

**`Brownfield.SRCU.unesc_cv_srcInRange` is GREEN at the FIRST build** (bf-278: `saltbuild EXIT=0`, 0 errors in both orders, no
`sorry`; SrcRN 3.7 s, SrcUv 50 s, SrcTypedUv 1.2 s).
- It states: on every store σ with `σ.R.lookup fr = some Lf` and `Lf ≤ 2⁶⁰`, D6's closed cap-var instance evaluates in-range atoms
  at every configuration of its ⟶₂ run.
- `Brownfield.S2BS.uv_srcInRange_typed` carries it onto the typed S2B instance.
- Both are on `[propext, Classical.choice, Quot.sound]`, as is every printed block lemma. `inR_not_const` is on
  `[propext, Quot.sound]`.

## Scored
| id | measured | verdict |
|---|---|---|
| UR1 | `inR_not_const (c : Const)` is green by `cases c` and one simp set (SrcR's own, SrcR.lean:360), on [propext, Quot.sound]. No lemma about any payload. | **HOLDS** |
| UR2 | The claim takes exactly `σ.R.lookup fr = some Lf` and `Lf ≤ 2⁶⁰`. That means **no user_args region, no size bound, no Args and no cell value**: one hypothesis fewer than strlcpy's (`dsize ≤ 2⁶⁰`). t is bounded by o, the invariant `0 ≤ t ≤ o ≤ Lf` read from the block map. The room checks (blocks 10 and 13) are split. | **HOLDS** |
| UR3 | One block per declaration: the 17 block lemmas (y0R … y18R, with blocks 1 and 3 as y1B/y3B) each walk one block. The two loops (y3R, y1R) walk nothing: they assemble the lemmas in term mode, each by strong induction on (Lf − o).toNat. The `.prim .not` tests at blocks 1, 3 and 5 meet vstepRSN's negated-constant split BEFORE any deciding rule. That is by the stepper's order, read from the source, and was not instrumented. | **HOLDS** (the "never decided" half by construction) |
| UR4 | `uv_srcInRange_typed` is one application of `ST.srcInRange_transfer` with stage 2's three link lemmas, on the three axioms. | **HOLDS** |
| UR5 | **Lines:** SrcRN 48 ≤ 60, SrcUv 269 ≤ 320, SrcTypedUv 20 ≤ 25. **Builds:** 1 ≤ 6, `ticket P2`, on committed sources. No limit was raised. | **HOLDS** |
| UR6 | `git diff --name-only --diff-filter=MDR b1a676d..HEAD` lists one file, tools/mk_strlcpy_cv.py: stage 0b's declared move of the generator into tools/cv_port.py (its `--check` reproduces the four committed ports byte for byte). No Lean file, no stepper and no source was edited. | **HOLDS** |

## Warnings in the new files (linter, recorded rather than silenced)
- SrcUv: five "automatically included section variable(s) unused" notes (y15R, y16R, y18R, y2R, y3B; `include hf hLf` puts them
  in every signature). Also "tactic does nothing" / "never executed" on y18R's `first` fallback (`srcR_ret (by hinr …)`, which the
  first alternative made unreachable), and two unreferenced variable names.
- SrcRN: one unused simp argument and one `<;>` style note in `inR_not_const`.

## Reading
- **Row 585's stage 3 cost 6 runs, and this one cost 1.** The difference is the three practices the pin named: one block per
  declaration from the first draft; jump states and conditions read from T's own term before writing (the block map found the
  three negated tests, and the t ≤ o invariant, before any Lean); and a rule for a shape the existing steppers could only reach
  through `hinr`, written generically rather than discovered at a timeout.
- **The single measure.** Strlcpy's copy loop needed a count induction because its bound came from the count. D6's two loops both
  advance from, and from's loads bound its offset, so one measure carries both, and no test is decided for termination.
- **Limits.** As for strlcpy, SrcInRange needs from's region in σ, which compile_x86's caller supplies through EnvRel's lookups. The
  claim that "no `.prim .not` was decided" is a reading of vstepRSN's order, not a measurement.
