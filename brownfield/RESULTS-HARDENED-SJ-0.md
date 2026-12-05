# RESULTS — STATUS-vir row 743, sum_copy's stages 0a + 0b (pinned bba00b4): HS3 FALSIFIED at the first build

Scored by the 175th vir head on local branch `brownfield-layer`. The order: the pin with its tool (bba00b4); the objects, committed
before any build (b5afabc); bf-543 (RED). The red HS4 was not built: it is a mutant of a green file, and there is none yet.

| id | measured | verdict |
|---|---|---|
| HS1 | TL_sum_copy_fcvj `cmp` 0 against the scratch print; SumCopyFcvjProbe and GreenSumCopyFcvJ `cmp` 0 against the dry run. | **HOLDS** |
| HS2 | bf-543: `wf_sf`, `fn_sf`, `ok2_sf`, `wf_sf_short`, `ok2_alloc` each on [propext] (the probe built; the controls hold). | **HOLDS** |
| HS3 | bf-543: `saltbuild EXIT=1`, **3 errors** (`^error:` form; 0 in the other form), `loopF` and `greenF` on `sorryAx`. Two causes, below. | **FALSIFIED** |
| HS4 | Not built (no green file to mutate). | **NOT REACHED** |
| HS5 | 1 log so far (bf-543) against the bound 3; no pre-existing file modified. | open |

## The two causes (each read from the log and the terms; nothing re-tried yet)
1. **:136:29 and :166:29, `unsolved goals` `⊢ 0 ≤ f (p + i) ∧ f (p + i) ≤ 255`:** the plain proof's simp line rewrites
   `0 + i` to `i` before the poison statement, and the step's simp had only `hfi` at `p + (0 + i)`. My own card
   (a seat card: "one fact per read in simp-normal form") said to give both forms, as GreenCaresSizeCvJ's
   `hbc'` does. A miss of a recorded lesson, not a new one. The fix: add `(hf (p + i)).1, (hf (p + i)).2` to each step's simp.
2. **:238:69, `Application type mismatch` at greenF's entry `mopR … rfl`:** the hardened term is NOT the plain term plus two
   statements. T's `--poison-join` also FILLS the frame array `buf` with −1 at entry, so that an unwritten i8 cell faults: **16
   stores of −1 at offsets 0–15** (`grep` of the TL files: plain 1 store, hardened 17; a token diff of the two dispatcher bodies:
   1,834 → 3,015 tokens, the insertion at block 0's head, and every later `.var` index shifted). The pin's "ONE line differs" was
   true and could not show this: T prints the whole dispatcher on one line, so a line diff counts every change as one. The
   census counts loads and poison statements only. **Lesson:** compare a T body by TOKENS, per block, before pinning.

## What the next pin needs (a design, not done here)
- The two steps' facts in both address forms (cause 1).
- greenF's entry: 16 `letRet_rule` + `stR (w := −1)` steps into `RegionAt pb 16 g` before the `16 < n` test (or one lemma that
  steps the fill), leaving buf = −1 at 0–15; `loopF` already quantifies over g, so it takes the filled buffer unchanged.
- **The claim may change:** read `PostF p pb L f m` first. If it states buf's cells beyond m as `g`'s, the hardened post must say
  −1 there (the poison fill is visible in the result), and HS3's "the statement is the plain one" is false for a second reason.
  Price the redesign (a design note, then a fresh pin SJ-0b) before any Lean; PRICE-HARDENED-NEXT's 5–9 logs did not see the fill.
