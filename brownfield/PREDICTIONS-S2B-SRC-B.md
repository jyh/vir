# PREDICTIONS — STATUS-vir row 573, stage 3: SrcInRange carried from `eCv'` to the typed instance (SURVEY-S2B-SEMANTIC §3.2)

Pinned 2026-12-01 by the 127th vir head on local branch `brownfield-layer`, BEFORE any Lean for this stage. When this was pinned,
stages 1 and 2 had their sources committed (d77c4a0, e179fb5) and their builds (bf-212, bf-213) queued. None of their results
had been read.

## The objects
- **`Brownfield/S2B/SrcTransfer.lean` (GENERIC, names no program).** It holds:
  - the converse of `match_stepInR`: a `Match I S` whose IR code is NotLet, with `StepInR I`, gives `Tm.HeadInR S.1`. That needs
    an `ARel` converse (mutual, mirroring `ARel.inR`) and the fact that a `Good` atom evaluates no prim;
  - `src_of_irRun`: `Match I₀ S₀ → InRangeRun I₀ → SrcInRange S₀`. It is proved through S1's `sim_step` (each source step is
    matched by IR steps) and `normalize` (a letE code steps to a NotLet one under the same plug);
  - `srcInRange_transfer`: for two closed configurations with one `lowerT`, `SrcInRange (t, σ) → SrcInRange (t', σ)`. It goes
    through `inRangeRun_of_src` (the B copy) at t and `src_of_irRun` at t'.
- **`Brownfield/S2B/SrcTyped.lean`:** `cv_srcInRange_typed`, which is `SrcInRange (instL 0 [cap g, cap b] (eTy crc len), σ)`
  under `hB`, from stage 2's `crc32_cv_srcInRange` and row 572's `cv_lowerT_link`.

## Predictions
| id | prediction | how it is read |
|---|---|---|
| SB1 | SrcTransfer.lean is GREEN within ≤ 5 builds and is ≤ 160 lines. Its theorems print axioms within the three. It edits no compiler file and no B file. | EXIT and axioms lines, `wc -l`, `git diff --stat` |
| SB2 | The converse needs exactly ONE fact about `Good` atoms beyond `Good`'s definition: an atom that evaluates to itself contains no `.prim`, so it is `Atom.InR₂`. No hypothesis on the program enters SrcTransfer. | the file's statements |
| SB3 | `cv_srcInRange_typed` is GREEN, on the three axioms, within ≤ 3 builds of SrcTyped.lean. Its proof cites `srcInRange_transfer`, `crc32_cv_srcInRange` and `cv_lowerT_link`, and NO new ⟶₂ lemma about crc32. | EXIT and axioms lines, the proof text |
| SB4 | **A red, pinned after the green and before its run.** `srcInRange_transfer` is stated WITHOUT its `lowerT` equality hypothesis (a mutant). The build is RED at that lemma's proof (where the equality is used), and the program file inherits no error of its own beyond the changed call. The count and lines are computed at the pin. | the error lines |

## What would show this wrong
- SB2 needs a hypothesis on crc32: the transfer is not generic, and every program on the S2B route would pay it again.
- SB3 needs a step lemma about crc32's run: the S1 route does not carry intermediate configurations, contrary to SURVEY §3.2.

## Limits
- This carries in-range-ness across annotations only. It says nothing about faults or values (row 572 carried the value).
- Builds are brownfield (O111): ticket P2.
