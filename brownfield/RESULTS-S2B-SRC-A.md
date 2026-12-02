# STATUS-vir rows 573/574, stage 2: SrcInRange over `eCv'` by R-STEP — results against PREDICTIONS-S2B-SRC-A (3987327)

Opened 2026-12-01 by the 127th vir head (PARTIAL) and finished 2026-12-02 by the 128th, on local branch `brownfield-layer`.
**Stage 2 is GREEN**: `crc32_cv_srcInRange` is proved. The receipt is bf-241, `saltbuild EXIT=0` (targets SrcR, SrcCv, SrcTyped):
- 0 errors in both orders, and 0 `sorry`;
- every `#print axioms` within `[propext, Classical.choice, Quot.sound]`;
- NO `set_option maxHeartbeats` anywhere. The 127th head's disclosed arm-A raise is removed.

## Scored
Counts are by script from the logs' header lines. A build of a module is any lake build whose target closure contains it.
SrcTyped imports SrcCv, which imports SrcR.

| id | measured | verdict |
|---|---|---|
| SA1 | SrcR is green, but after **15 builds** against ≤ 4: bf-213, 215, 216, 218, 220–222, 224–227, 229–231 and 241, with the 12 attempts/ probes excluded. It is **429 lines** (`wc -l`) against ≤ 180. Its closure has none of the originals. | **FALSE** (builds and lines) |
| SA2 | Beyond the renames, s4 is a new lemma and block 4 is CUT (s4 + s4b, with `substSeq` and the generated `b4tail`), and s9's ret line changed. That is well over 8 lines. | **FALSE** |
| SA3 | Every `HeadInR` side goal in s0–s9 closes inside the stepper, `goR` or `jR` (by `hinr`), EXCEPT two. In s4's cut, the two crc words that cross are taken by explicit `srcR_mopB` steps, whose prim-free heads are closed by the term `inRL_of_noPrim rfl` written in s4. The arithmetic is two facts, as predicted: the offset bound (omega from `0 ≤ o`, `o + la = len`, `len ≤ B`, `B ≤ 2⁶⁰`) and the table index. But the table index is closed by "every 64-bit `toInt` is in range" (`inR_toIntW`, via `inR_zadd_toInt`), NOT by `and255`. | **PART FALSE** (2 hand-closed heads; the index fact differs) |
| SA4 | `crc32_cv_srcInRange` is GREEN on the three axioms (bf-241). But that is at SrcCv's **15th** build (first: bf-213) against ≤ 6, and the stage took 15 builds plus 12 probes against ≤ 10. | **FALSE** (builds); the theorem HOLDS |
| SA5 | Run as bf-242, after the pin (68ea9a0): `saltbuild EXIT=1`, with 11 error lines in the `file:L:C: error` order (0 in the other). They fall on exactly lines **112** ×3, **96** ×4, **97** ×2 and **78** ×2, each one `simp made no progress` and, on the two jump lines, `could not synthesize default value for parameter 'hA'` beside it. Lines 97 and 78 are equal; no other line errors. That is every clause of the pin. | **HOLDS** |

## What was learned (each from a log; bf-233 … bf-240 are attempts/ probes)
- **The quadratic cost was a tactic that never fired.**
  - `hinr`'s `with_reducible refine inR_add1 ?_ ?_ ?_` leaves the implicit `x` (the base's value, absent from the conclusion)
    unassigned, and `refine` refuses it. So every offset-chain link went to the simp fallback.
  - bf-235 measured block 4's eight buf loads at 4.6k → 221k heartbeats by depth (645,637 of 1,020,739).
  - bf-238's on-axis control: refine matches neither `inR_chain2` nor `inR_add1`, and `apply` matches both. With `apply`, x was
    still unassigned when omega met `inRange ?x`.
  - The 127th head's "depth-8 control passes, inR_add1 works" was a control OFF the axis: it passed by simp. SrcR now
    carries an on-axis control with no simp fallback.
- **The fix:**
  - `inR_chainE1 … 8` put the base's value in ONE ∃. The ∃ is closed by `⟨_, rfl, …⟩`, so rfl assigns x before omega runs, and
    the conclusion carries every implicit.
  - Buf loads 645,637 → 43,681 (bf-239). The table index, by `inR_zadd_toInt`: 110,330 → 32,268.
- **srcR_mopB's erasure cost more than it saved** for block 4: 1,020,739 with it, 751,346 with exact values (bf-235 A vs B).
  The stepper now carries exact values; srcR_mopB is kept for the cut.
- **Clearing dead locals** each step saved about 15% (bf-235 C). It is not used.
- **What remains is vnorm**, about 1.2–1.6k heartbeats per step, proportional to the remaining term. Block 4's whole walk was
  247,954 (bf-239), over one declaration's 200,000.
- **The cut:** after 55 bindings (four rounds), measured as 132,909 + 115,045.
  - `s4b` proves the rest and the jump over `substSeq [buf cap, y₂, y₁, la − 8, sC …, FatCv] (raiseT b4tail)`.
  - `b4tail` is T's block 4 after 55 bindings, sliced from T's bytes by `tools/split_block_cv.py 4 55`, with its free indices
    renumbered to the six live ones. It regenerates byte-equal.
  - s4 walks 55 bindings, normalises s4b's statement, and closes by `exact`. A wrong renumbering would red that line.

## SA5 — the mutant, PINNED here after bf-241's green and BEFORE its run
- **The mutant:** attempts/SrcCvMutSA5.lean is SrcCv.lean in namespace SRCM5 with BOTH `hB`s weakened to `≤ 2 ^ 64`: the section
  variable (line 53) and the top theorem's hypothesis (line 150). Weakening only the section variable would red the top
  theorem's call, which is not the axis. No line is added or removed, so the line numbers are the green file's.
- **The axis:** an offset chain's `inRange (o + k)` needs `o + k < 2⁶³`, and only `B ≤ 2⁶⁰` gives it. By the census (SURVEY
  §3.0, tools/census_crc32_adds.py), chains occur only in blocks 4 and 7.
- **Predicted error LINES, exactly these four:**
  - **112**: s4's walk. Block 4's buf loads at depths 1, 2 and 3: three failures.
  - **96**: s4b's walk. Depths 4–7: four failures.
  - **97**: s4b's jump `hA`, depth 8: one failure.
  - **78**: s6's succ-case jump `hA`, block 7's `o + 1`: one failure.
- **Predicted to carry NO error:** s9, s8 and s3 (block 3 and block 5); s0 (blocks 0 and 2); s4's `srcR_mopB` steps and bridge
  (lines 113–121); s6's walks (lines 72–77; block 7's own load is at the chain base, prim-free); and the top theorem.
- **Message counts:**
  - one message per failing step on lines 112 and 96 (3 and 4), since a nested failure inside `refine` is logged once;
  - lines 97 and 78 carry the SAME count as each other, 1 or 2 (an auto-param failure may log a companion message, bf-233).
- **WRONG IF** any other line errors, any of the four lines is clean, line 112 ≠ 3 or line 96 ≠ 4 messages, or lines 97 and 78
  differ.

## Limits
- SrcR's rules are for READ-ONLY steps. A program that stores needs the Triple-level route (SURVEY §3.1 R-TRIPLE).
- `genOk` is a stated policy chosen for crc32's data path. A program whose branch or bound reads an xor, and, shift, zext or
  narrow `ofInt` result must not use it.
- The cut's index renumbering is a script's output. It is checked where it is used (the bridge `exact`), not by a proof
  about the script.

## Addendum 1 (2026-12-02, the 134th vir head): evidence's READ-573-574 (seat 15cddbb3dc) LOW 2 and NOTE 1
No verdict moves.
- **The header's "NO `set_option maxHeartbeats` anywhere" is too wide.** It holds for SrcR, SrcCv, SrcTyped and every S2B file.
  It does not hold for their closure: SrcTyped's 95 local modules include Brownfield/TLGreen.lean (4,000,000 and 50,000,000) and
  Brownfield/Green.lean (4,000,000, twice). Each of those is a `set_option … in` scoped to its own declaration, and none is in
  this stage. Read the header as: no `maxHeartbeats` in SrcR, SrcCv, SrcTyped or any S2B file.
- **Counting rule (NOTE 1):** SA1's "builds" counts every lake build whose target closure contains the module.
  RESULTS-S2B-ENV's SE4 counts elaborations. RESULTS-S2B-ENV Addendum 1 gives that file's figures under both rules.
