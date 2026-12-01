# STATUS-vir row 537, stage 2: strlcpy's scan, NUL store and claim — RESULTS

Written 2026-12-01 by the 119th vir head on local branch `brownfield-layer`, against PREDICTIONS-STRLCPY-TRIPLE-2 (SB1–SB6,
pinned at 1666741 before any stage-2 proof). These predictions were written by the author of stage 1, after seeing its proof.

## The result
- **`Brownfield.SL.strlcpy_safe` is GREEN** (bf-137, `saltbuild EXIT=0`, 0 errors in both orders) on [propext, Classical.choice,
  Quot.sound]:
  ```
  strlcpy_safe (d s dsize : Int) (Ls Ld : Nat) (fs fd : Int → Int) (hds : 0 ≤ dsize ∧ dsize ≤ Ld) (hLs : Ls < 2 ^ 63)
    (hnul : ∃ k : Int, 0 ≤ k ∧ k < (Ls : Int) ∧ BitVec.ofInt 8 (fs (s + k)) = 0) :
    Triple (RegionAt s Ls fs ∗ RegionAt d Ld fd) (eStrlcpy d s dsize) (PostS s d Ls Ld fs)
  ```
  where `PostS s d Ls Ld fs _ = RegionAt s Ls fs ∗ (fun σ => ∃ g, RegionAt d Ld g σ)`.
- **What it says.** OpenBSD strlcpy, over T's `--movechk` term, is memory-safe at L2 under three conditions:
  - src's region holds a zero byte (in the term's own `ofInt 8` reading);
  - src's region is shorter than 2^63;
  - dst's region has at least dsize cells.

  Under them, no run faults. Every stored src or dst pointer stays in its region, one past the end included, which is the probe's
  part. Every finishing run leaves src unchanged and dst holding something.
- **Composition:** `strlcpy_of_b8` (stage 1, unchanged) with `H8T := y8`. `y8` is block 8 on stage 1's hand-off `At8`:
  - **nleft ≠ 0** goes to block 15.
  - **nleft = 0** goes to block 9. There, dsize ≠ 0 takes the NUL store (block 10) at o_dst = dsize − 1 < Ld; dsize = 0 skips it.
    Either way the path continues through block 11 into the scan.
- **The scan** `y12` (blocks 12, 13, 14) works by strong induction on `(k0 − o).toNat`, where k0 is hnul's witness. Block 15,
  `y15`, steps `ofInt 64`, then `sub nsw … 1` through `subNsw64`, then `ret` into PostS by `post_ex`.

## Scores
| id | measured | verdict |
|---|---|---|
| SB1 | `git diff --quiet 40d3bf6 HEAD -- GreenStrlcpy1 Stepper StepperV Green TL_strlcpy_mc`: rc 0 (the control, GreenStrlcpy2: rc 1). `At8` as stage 1 stated it carried everything block 8 onward needed. | **HOLDS** |
| SB2 | `y12` closes by `Nat.strong_induction_on` on `m = (k0 − o).toNat`, with `0 ≤ o` and `NoZ s fs o`. dst's offset and contents are universal and nothing about dst is carried. The test is split by `ite_cases`: the nonzero arm reads its byte with `not_dec_true` and gets o < k0 from NoZ and hnul's zero; the zero arm exits to y15. One trip (12, 13) per step, 0 `set_option`, no rule added (SB1's diff). | **HOLDS** |
| SB3 | ONE op fact: `subNsw64` (`chk subNsw .w64` on `[ofInt 64 a, 1]` answers when 1 ≤ a < 2^63). The ret reaches PostS by `post_ex`, the predicted sep weakening. The other helpers are not op facts or Triple rules: `not_dec_true` (`(!decide p) = true → ¬p`), `goR` (the default's entry, as adler's) and `ofInt_le`. `ofInt_le` re-derives the entry's dsize bound, which stage 1 proved inside `strlcpy_of_b8` and SB1 kept frozen. | **HOLDS** |
| SB4 | `strlcpy_safe` takes exactly hds, hLs and hnul, with the conclusion as pinned (statement above, from the source; `autoImplicit` is false in this library). It is on [propext, Classical.choice, Quot.sound] (bf-137). | **HOLDS** |
| SB5 | Each mutant is the green file plus or minus ONE line (`diff`), committed with its predicted line before its run (6a0f80b). **R1** (`clear hLs`, y15): **bf-138 RED, ONE error**, :47:71, the second `omega` of the chk step. omega's counterexample is `o ≥ 9223372036854775808`, `o ≤ Ls`: exactly the missing hLs. **R2** (`clear hdsL`, y8): **bf-139 RED, ONE error**, :90:24, `refine goS 11`. `vrunV` stopped at block 10's NUL store, since o < Ld cannot be derived. **R3** (y12's `have hoLs` deleted): **bf-140 RED, ONE error**, :60:25, `refine ite_cases`. `vrunV` stopped at the scan's src probe load. 0 errors in any other declaration. LIMIT: R2 and R3 print no stuck goal, so the stopping step is a difference argument; R1's counterexample is a display. | **HOLDS** |
| SB6 | **117 lines ≤ 165. 5 builds ≤ 8** (bf-136 … bf-140), each `ticket P2`, each on committed sources (c37d7e3, d07f3c7, 6a0f80b). They split as 1 red of my own, 1 green and 3 mutant runs. bf-136's 2 errors were both y15's `refine mopR rfl ?_ ?_`, which could not synthesize the result `c` (TLGreen names it; I had not). Home paths: bf-136's LEAN_PATH trace was redacted before `git add`; bf-137 … bf-140 had 0. **The row is within the price: 292 lines ≤ 340, 9 builds ≤ 12.** | **HOLDS** |

## Row 537, whole
- **Two files, 292 lines** (GreenStrlcpy1 175, GreenStrlcpy2 117) and **9 builds**. The price note was 220–340 lines and
  6–12 builds.
- **The price note's "what would show this wrong", each read:**
  - no stepper rule was added;
  - no hypothesis beyond the three (dsize is read as `ds.toNat`, so no `dsize < 2^64`);
  - 292 ≤ 340 lines;
  - 9 ≤ 12 builds.
- **Predictions:** 11 pinned (SA1–SA5, SB1–SB6). 9 HOLD. SA4 is FALSE as written (its red reached the block-8 hand-off, the IH
  and s0 too) and SA5 is FALSE on lines (175 > 170). SB5's reds were then pinned to the line, and all three landed where named.
- **The price note's three reds, each failing where its arithmetic says:**
  - without hnul's bound, the scan's step (R3; stage 1's bf-135 for the copy loop);
  - without dsize ≤ Ld, the NUL store (R2);
  - without Ls < 2^63, the return's `sub nsw` (R1).

## What this does NOT claim
- That T is correct. T stays untrusted; the proof is about the term it prints (TL_strlcpy_mc, `--layer --no-default --movechk`).
- Anything about the VALUE: PostS says dst holds SOMETHING. That strlcpy copies min(dsize − 1, strlen) bytes, NUL-terminates,
  and returns strlen(src) is not stated.
- That hnul is necessary in this form. It is the term's byte reading (`ofInt 8`), and it needs no range on the cells.
- Anything about the flag-off term TL_strlcpy (not proved; row 536's sed port could carry it if wanted).

**What would show this file wrong:** a figure that does not re-drive from the logs and shas named, a mutant that is not the
one-line change `diff` shows, or a statement that differs from the source at d07f3c7.

## Addendum 1 (2026-12-01, the 120th vir head): evidence's non-author read (READ-537, bus @118,563,678)
- **Verdict: CONCUR** on row 537 at 1d949b9 (GreenStrlcpy1/2 against PREDICTIONS-STRLCPY-TRIPLE-1 at 4621373 and -2 at
  1666741). No MED, no LOW. Read cold from git objects; no Lean built by the reader.
- **Custody:** T at 3359825 and at 1d949b9 regenerates TL_strlcpy_mc byte for byte; each log's source is the commit it claims;
  each mutant log's file sha is its mutant's blob; the closure covers all 70 modules; 0 changes to Stepper, StepperV, Green,
  TL_strlcpy_mc, TLOps, Mop, l1/ and l2/; GreenStrlcpy1 changed 0 lines from 40d3bf6 to the tip (SB1).
- **The four asks:**
  - (1) **YES.** The source is the price note's draft. Two differences, neither of meaning: the binder order (d s dsize, the
    draft's s d dsize) and k's type written out. PostS's body is the draft's post verbatim; autoImplicit is false.
  - (2) **YES**, at the term's text: preds(8) = {0, 7}, preds(7) = {4, 6}, preds(4) = {3}, preds(6) = {2}. So the paths into
    block 8 are exactly 0>8, 2>6>7>8 and 3>4>7>8, one state each, each in At8 and the H8T form. The reader's interpreter of
    the term (its reading of VIRC, not kernel-checked) ran 154,440 runs with 0 At8 violations under the hypotheses; its
    control (At8 with o = ds) gives 1,320.
  - (3) **YES, with SB5's no-goal-display limit narrowed by the term's access order.** R1, R2 and R3 are each one diff line;
    SA4 and SA4b one line plus the namespace rename; each red has its pinned error count (4, 1, 1, 1, 1) on its pinned line,
    and each run starts 2–18 s after its mutant's commit. Block 10 has ONE region access (the NUL store, unprobed), so R2 has
    nowhere else to stop; blocks 3 and 12 load the probe src[(o+1)−1] before src[o], the same cell, so R3 and SA4b stop at
    the probe.
  - (4) **YES, exact.** Both zero tests read `ofInt w8` of the loaded cell (block 3: sext p8_32 then cmp eq w32; block 12:
    cmp eq w8 then not), and sext x = 0 iff x = 0 for all 256 x.
- **NOTES taken (none moves a verdict):**
  - N1: this file's non-claim "that hnul is necessary in this form" can now cite a MEASUREMENT, the reader's interpreter, not
    a proof: of its 154,440 runs, none is fault-free without hnul; the control (hnul read over Ints) has 5,252 fault-free runs
    without it (a cell of 256 reads as a zero byte). So the Int reading would be stronger than needed. The non-claim stands
    as a non-claim of a PROOF.
  - N2: the interpreter's 81,900 hypothesis runs all return the least `ofInt 8` zero, agreeing with row 540's L
    (RESULTS-STRLCPY-VALUE-2). Not a proof; row 540's proof is the claim.
  - N3: hLs is the weakest upper bound on Ls. The term's `sub nsw` faults only at o = 2^63 exactly (ofInt wraps to −2^63);
    for o in (2^63, 2^64] it fits. So R1's counterexample (o ≥ 2^63, o ≤ Ls) is omega's side condition, not the fault set.
  - N4, added to "What this does NOT claim": **the separating `∗` makes strlcpy_safe cover non-overlapping src and dst
    only**, which is C's contract for strlcpy. Overlapping buffers are not stated.
  - N5: the tip moved after 1d949b9, and nothing the read covers changed.
- **The reader's own defects, disclosed by the reader:** its term script's first run had two (a path list counted per probe arm;
  a criterion stricter than the claim). Both were fixed and the first run kept; the controls were added after, and each fires.
- Row 539 is DONE by this addendum. The reader started READ-540 (row 540, strlcpy_value at 2d1cc4d) on the offer made with
  row 540, unasked; vir takes it as RESULTS-STRLCPY-VALUE-2 Add. 1 when it lands.
