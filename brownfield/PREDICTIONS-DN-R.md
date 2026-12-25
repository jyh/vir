# PREDICTIONS-DN-R — STATUS-vir row 841 (PRICE-MUSL-DN-0B stage R): musl v1.1.1's __dn_expand refuted in Lean at the overflow's instance (pinned before any build)

Written 2026-12-06 by the 206th vir head on local branch `brownfield-layer`. **Pinned BEFORE either build.** The form is row
822's (PREDICTIONS-UNESC-W-R, RefuteUnescW), over two regions instead of four. **Every statement of a result names B1's ASSUMED
contract: under `--one-region base:end,src` the parameters `end` and `src` point INTO base's region and enter as Int offsets;
the caller guarantees 0 ≤ each offset ≤ base's length; T checks none of it. Both witnesses meet it.** Both terms are musl's text
under D1; they are RESULTS-DN-0A's objects (DnExpandJProbe's `e_v1`, `e_v2`).

## The objects
- `tools/mk_dn_wit.py` and its output `Brownfield/DnExpandWit.lean` (1,537 B, sha256/12 58d64f9a8946): the two witnesses, from
  object-MUSL/dn_census.py's TARGETED cases (imported): **D1 = T1** (message `03 61 62 63 03 64 65 66 00` at base 0, dest 4
  cells of 0xAA at 9; end 9, src 0, space 4) and **D2 = T6** (`01 61 00` at 0, dest 10 cells at 3; end 3, src 0, space 10).
  dest's fill is dn_native.c's (the generator refuses otherwise). The generator refuses unless T regenerates both TL files byte
  for byte. **T, from these stores:** v1.1.1 on D1 STUCK at step 644, `load index fault p=9 i=4`; v1.1.2 on D1 DONE at step 730
  returning -1; on D2 v1.1.1 DONE at 491 and v1.1.2 at 600, each returning 3. The native census agrees (T1: v1 ASan WRITE at
  DEST+4, v2 RET -1; T6: RET 3 both).
- `Brownfield/RefuteDnExpand.lean` (6,567 B, a89227e4c39d): `wst2`/`P2`/`pre2` (two regions by RefuteUnescW's `regB`, the
  precondition and WF DERIVED from L2's op triples), `eD` (Γ₀ = [CAP_dest, CAP_base], index 0 first, substituted dest then
  base), `frag_v1D1`, the runs `v1D1_v` (verdict), `v2D1_r`, `v1D2_r`, `v2D2_r` (`retOf`, the returned Int, a small value),
  and `v1_refuted_D1` by `refute_of_stuck_e`. Fuel 4000 for every run (T's longest is 730 steps; D6 measured Lean at 1.5× T).
- `attempts/RefuteDnExpandRed.lean` (2,166 B, 5106f110ae07): six reds, each changing only a SMALL half (the heavy runs are the
  green's own TRUE facts, a seat card), or a 10-step run.
- `tools/open_census.py` over all three Lean files: 0 findings. Namespaces `Brownfield.DNW` and `Brownfield.DNR` are new.

## Predictions
| id | prediction |
|---|---|
| DNR0 | `Brownfield/DnExpandWit.lean` equals a fresh regeneration (`cmp` 0) at the pin and at scoring; the tool prints both TL files IDENTICAL. |
| DNR1 | bf-942, `PRIO=P1 ./logged-build.sh bf-942 Brownfield.RefuteDnExpand`: `saltbuild EXIT=0`; 0 errors in both orders; 0 `sorry`. Each of the 7 `#print axioms` lines lists a subset of {propext, Classical.choice, Quot.sound}: no `sorryAx`, no `Lean.ofReduceBool`; `frag_v1D1` reads `[propext]` (frag_vuW1's line). |
| DNR2 | `v1D1_v` holds: v1.1.1's S1 run from D1 STICKS at a `load` of (cap 9, int 4), dest's cell one past its four, T's cell exactly (movechk's probe; the native WRITE at DEST+4). Lean's step count is not measured (only ≤ 4000). |
| DNR3 | The controls hold: `v2D1_r` = `some (-1)` (the fix's room check), `v1D2_r` = `v2D2_r` = `some 3`. So the stuck verdict is the term's on these bytes, not the store's or the instrument's. |
| DNR4 | `preD1` (the precondition at D1, from L2's op triples) and `v1_refuted_D1` are green: `¬ Triple (P2 msgD1 destD1 bBD1 bDD1) (eD (e_v1 endD1 srcD1 spaceD1) bBD1 bDD1) Q` for every Q. |
| DNR5 | bf-943, `PRIO=P1 ./logged-build.sh bf-943 attempts/RefuteDnExpandRed.lean` (after bf-942 green): `saltbuild EXIT=1`; exactly 6 errors in both orders, each ``Tactic `decide` proved that the proposition … is false``, at 19:15 (DRR1), 24:15 (DRR2), 29:2 (DRR3), 34:15 (DRR4), 39:2 (DRR5), 42:66 (DRR6); no other error; no abort (no `Stack overflow`, EXIT not 134). |
| DNR6 | 2 logs, against the row's bound of 3. `git diff --name-only --diff-filter=MDR <this pin>..HEAD` lists 0 files at scoring. |

## What would show this wrong
- Lean's stuck cell differing from T's, or Lean's run not sticking on D1: a finding about T against S1 (every agreement so far
  compared T with the native binary), not a repair target. It goes on the bus with the cell Lean reports.
- Lean's run needing more than 4000 steps: `v1D1_v` would then be a FALSE big decide (not stuck, not done), which can abort the
  build (a seat card). Declared here; T's 730 at Lean's measured 1.5× is about 1,100.
