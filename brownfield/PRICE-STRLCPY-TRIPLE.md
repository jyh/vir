# STATUS-vir row 537: strlcpy's SAFETY triple — the price and design, before any code

Written 2026-12-01 by the 118th vir head on local branch `brownfield-layer`, after row 535's intake (RESULTS-T-STRLCPY, e0d50f1)
and row 538 (3359825). No code and no build. The writer will also be the builder.

## The claim (a draft; the predictions pin it)
`strlcpy_safe (s d dsize : Int) (Ls Ld : Nat) (fs fd : Int → Int)
   (hds : 0 ≤ dsize ∧ dsize ≤ Ld) (hLs : Ls < 2^63)
   (hnul : ∃ k, 0 ≤ k ∧ k < Ls ∧ BitVec.ofInt 8 (fs (s + k)) = 0) :
 Triple (RegionAt s Ls fs ∗ RegionAt d Ld fd) (eStrlcpy d s dsize) (fun _ => RegionAt s Ls fs ∗ (fun σ => ∃ g, RegionAt d Ld g σ))`
- **src is unchanged**, **dst holds something** (any g), and **no run faults**.
- **The term** is T's under `--layer --no-default --movechk` (TL_strlcpy_mc), as row 536 left adler. So the claim also says every
  stored src and dst pointer stays in its region, one past the end included. The flag-off term can follow by row 536's sed port
  if it is wanted.
- **hnul is stated in the term's own reading of a byte** (`ofInt 8`, which both zero tests go through: the copy loop's
  `sext i8` then `icmp eq 0`, and the scan's `icmp ne i8 0`). That needs no range on the cells.
- **hLs** keeps C5's difference, minus 1, inside `sub nsw`'s signed range at the return.
- **Why each hypothesis:** without hnul the scan reads past src's region, a fault (the Triple rules out every fault: Logic.lean's
  definition). Without dsize ≤ Ld the NUL store `*dst = '\0'` at offset dsize − 1 can fall outside dst.

## The machinery, as it stands (no new stepper rule expected)
- **Two regions:** the frame is `RegionAt s Ls fs ∗ RegionAt d Ld g`, src LEFT and dst RIGHT.
  - src is only loaded, by Green's `ldL`; dst is only stored, by `stR`, which updates g. No load of dst and no store to src.
  - `vstep` already tries `ld1`, `ldL`, `ldR`, `stR` in that order.
- **Value branches that a loop needs to KNOW:** the copy loop's break and the scan's test. Both use StepperV's `ite_cases`, which
  hands each arm its Boolean, not `ite_both`.
- **The state:** the layout is [dsize, dsize.addr, nleft, osrc, src.addr, dst.addr, dst, src]. The first three are `bits 64`, the
  three offsets are ints, and the two caps come last.
- **Heartbeats:** one loop trip per declaration from the start (bf-115, bf-125).

## The proof, in stages (each with predictions first and a RESULTS file)
1. **The chain and the copy loop.** 16 blocks.
   - The invariant at while.cond: o_src = o_dst = dsize − nleft, 1 ≤ nleft ≤ dsize, and NO zero byte in src[0, o_src). The last
     fact is the copy loop's gift to the scan.
   - Induction on nleft.toNat.
   - The break arm (a zero byte was copied) leaves nleft ≠ 0, so it skips the scan.
2. **The scan, the NUL store and the claim.**
   - The scan's invariant: no zero in src[0, o) and the k of hnul with o ≤ k. Induction on k − o, by ite_cases on the loaded
     byte.
   - The NUL store at o_dst = dsize − 1 < Ld (dsize ≠ 0).
   - The return's difference o_src − 0 ≥ 1: every path reads at least one byte of src.
3. **A red:** a mutant fixture or a dropped hypothesis, each failing where its arithmetic says. Without hnul: the scan's step.
   Without dsize ≤ Ld: the NUL store. The movechk probes: the dst probe at o_dst.

## What it costs
- **About 220–340 lines.** adler's safety proof was 276 lines for 31 blocks over one region. strlcpy has 16 blocks but two
  regions, two loops with value facts and an existential post.
- **6–12 builds at P2.**
- **Risks:**
  - (a) the copy loop's "no zero in src[0, o)" through the `sext i8 → i32` compare;
  - (b) the existential post at each `ret`;
  - (c) `ldL` and `stR` chosen in the right order by `vstep`'s `first` when both regions are live.

## Default (taken unless a word comes; reversible)
Predictions first for stage 1, then T's term regenerated as TL_strlcpy_mc (generated, never edited), then the stage-1 proof.

**What would show this note wrong:**
- a stepper rule that has to be ADDED;
- a hypothesis beyond these three that the proof cannot do without;
- more than 340 lines;
- more than 12 builds.
