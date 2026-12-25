# RESULTS — STATUS-vir row 610: the stage-3 cut planner (PREDICTIONS-CUT-PLANNER, pinned 7aeafff)

Scored by the 138th vir head on local branch `brownfield-layer`. No Lean was run. The order:
1. the pin (7aeafff);
2. tools/cut_planner.py committed BEFORE its first run (08bba4c), its docstring holding the mapping below;
3. its selftest PASS, and three backward mutants each red in a symlinked scratch mirror;
4. the counting run, `logs/cut-planner.out` (rc 0; it reproduces: `python3 -I tools/cut_planner.py`);
5. the pin's read of the Src file of each flagged negative.

## The mapping the pin asked for first
block_map.py treats ANY `ite` whose condition is an `eq` as a tag test. Under `--no-default`, T ends the tag chain with the last
block's body. m2's last block (tag 9, while.end, Lean y9R) begins with movechk's guard `t + 1 = 0`.

So block_map prints that block as two: "block 9" is the guard's then arm, "default (block 10)" its else arm. The guard itself is
printed nowhere. PREDICTIONS-M2-SRC recorded the same split ("its '11' is 10 Lean blocks").

bf-330's ten steps are the unprinted guard (else), then the nine lines of "default (block 10)" down its else arm.

The planner reads tag tests exactly (`eq[x.0, (k,)]`). It compares block_map's header count with T's block count for each
program. m2 is the only program split: 10 blocks, 11 headers. The other five match.

## The calibration, derived
- **k = 10.** bf-330.log's two error sites map into the probe file, at the log's sha, as 161 → c10 and 167 → cfull. c1–c9 are clean.
- **The arm.** It is decided by evaluating each guard at t = 1, which meets the probe's hypotheses 0 ≤ t and t ≠ 0. t is x.3, by
  m2's layout.
- **The arm's length** is 10, equal to the probe's largest cut (CONTROL).
- **θ = 6:** the guard, two probe loads, two stores, and the `t = 0` test. The `t = 0` arm (cz, green) has 8 steps, 5 free.

## Scored
| id | measured | verdict |
|---|---|---|
| CP1 | T regenerates all six committed TL files byte for byte under the flags the tool declares (crc32 and adler `--layer --no-default --cap-var`; strlcpy, D6 and m2 `+ --movechk`; sum_copy `+ --frame-cap`). | **HOLDS** |
| CP2 | θ = 6 (≥ 4 predicted). | **HOLDS** |
| CP3 | Positives flagged 4/4 (crc32 b4 = 8, strlcpy b3 = 6, adler b18 = 16, adler b24 = 16). Negatives flagged **2 of 87**: D6 b12 and m2 b8, each with score 6. Neither moves to the positives on the read (below). | **FALSE** |
| CP4 | The raw count at k = 10 flags 3 negatives: crc32 b7 (raw 14), D6 b12 (12) and m2 b8 (12). | **HOLDS** |
| CP5 | No single θ separates the sets. The lowest positive (strlcpy b3, 6) equals the highest negative (D6 b12 and m2 b8, 6) and θ itself. | **the fallback is the finding** |

**The Src reads (the pin's rule for a flagged negative):**
- **m2 b8, y8R** (Brownfield/S2B/SrcMv.lean:80). It is ONE declaration: `goR 8`, one `vrunRSN FatMv_subst`, one `jR`, with no cut.
  It was on the axioms at m2's first Src build (bf-328, whose one error is :56:4 in y9R).
- **D6 b12, y12R** (Brownfield/S2B/SrcUv.lean:103). It has the same three lines, with no cut. D6's first Src build (bf-278) was
  EXIT=0 with 0 errors.
- Both blocks are the same C statement (`*to++ = *from++`), and both stay NEGATIVES.

## The finding
**A step count cannot order stage-3 cost across blocks.**
- **bf-330's c10** holds ONE arm of m2's default, ten steps with 6 free, and it crosses the per-declaration budget.
- **y8R** walks a 12-step arm with 6 free, plus three more arms, in one declaration, and is green.
- So equal free counts, and a larger raw count, cost less in y8R. The per-step cost differs by block.
- The bank's hypothesis, a budget per declaration over all arms, does not explain it: c10 holds the costly arm alone.
- CP5's fallback stands: the next measurement is a profile (tools/hb_profile.py) of y9R's arm against y8R's, not a better count.
  Candidate causes, NOT measured: the `ret` leaf's `hinr` close, the depth-3 probe offsets (`sub[add[add[t,1],−1],1]`), and
  y9R's `goRR`/`unfold mvRet` entry against `goR`.

**What the rule does do, measured:**
- **At θ = 6 it flags 7 of 93 blocks:** the 4 positives, the calibration and the 2 negatives above.
- **Every block that needed a cut is among the 7.** Used as a screen ("profile a flagged block before writing its lemma"), it
  would have sent 7 blocks to a profile and missed none.
- **This is a description of the six programs, not a prediction.** No seventh program has tested it.

**Post hoc, NOT pinned and NOT scored:**
- A raw count at 15 would separate this run's positives (minimum 15, strlcpy b3) from its negatives (maximum 14, crc32 b7).
- The calibration refutes it inside m2: the default crossed at 10 raw steps while b8 (12) was green.
- It is recorded so that no later head takes it as a rule that was found.

## Corrections
- **The 137th head's bank said m2 b8 has "7 free steps"**, but its own list had six items. The tool counts 6.
  - The scored finding is unchanged: b8 is flagged at θ = 6.
  - That bank is a fleet record. It is annotated by this file and STATUS-vir row 610, not edited.

## The selftest (`--selftest`) and its mutants
- **The arms:**
  - S1, the free classifier: 6 cases, including a store whose VALUE names x.3 and a cap slot;
  - S2, the subject control red on a wrong flag and on another program's file;
  - S3, the exact tag test refuses block_map's loose reading;
  - S4, the calibration arm depends on the slot it is evaluated at.
- **The backward mutants**, each in a scratch mirror (the tree is never written):

| mutant | what it changes | result |
|---|---|---|
| control (unmutated) | nothing | PASS |
| M1 | offset read from the value operand | 2 S1 arms red |
| M2 | block_map's loose `eq` test | S3 red |
| M3 | x.0 counted as a slot, the cap operand read | 1 S1 arm red |

## Addendum 1 (2026-12-02, the 138th head, after RESULTS-WEIGHTED-PLANNER): strlcpy b3 is a TRIP positive
No verdict above moves.

**The record.** RESULTS-STRLCPY-SRC says block 3 PASSES alone (bf-266/267). The budget was spent over the succ trip's blocks in one
declaration, and the cure cut the TRIP (s2R0, s3R, s5R). The positive list, from SURVEY-S2B-FIFTH Addendum 2 (now annotated there),
named it as a block. Read against that record, these sentences above change:
- **CP3's "4/4"** includes a block whose own walk fits. The free rule flagged it because its score (6) equals θ.
- **CP5's overlap** ("the lowest positive (strlcpy b3, 6) equals the highest negative") rests on that block.
  - Without it, the three per-block positives score 8, 16 and 16, and every negative is at most 6.
  - The overlap that remains is between the CALIBRATION (m2 b9, needed a cut, 6) and the negatives D6 b12 and m2 b8 (proved whole,
    6). That is the pair the step profile measured (RESULTS-STEP-PROFILE).
  - The finding, that a count cannot order cost, stands on that pair alone.
- **"Every block that needed a cut is among the 7"** holds for the per-block positives; strlcpy's event was never a single block.
- **The post-hoc raw-15 line** names strlcpy b3 as its minimum positive. Without it, the per-block positives' raw minimum is 96
  (adler b18).
