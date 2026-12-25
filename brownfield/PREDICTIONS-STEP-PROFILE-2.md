# STATUS-vir row 613: a SECOND step profile — the weighted model's three assumptions, pinned BEFORE the profile is built or read

Written 2026-12-02 by the 138th vir head on local branch `brownfield-layer`, after RESULTS-WEIGHTED-PLANNER (b1df7b4).

**When this file is committed,** attempts/StepProfileM2b.lean has been generated and not built.

## Why
The weighted planner fitted its weights on two decided arms and ASSUMED three classes:
- a load at one prim (W(load, 1) = W(load, 2)/2 = 10,717.2, derived);
- a SPLIT ite (W(load, 0) = 1,809);
- a guard decided TRUE (weighted as the FALSE one).

m2 has all three, under the same stepper (vstepRSN) and instrument as bf-346:
- **y2R (block 2):** letE, a load at `add[x.4, (0,)]` (1 prim), three `.m`, then `ite cmp`, SPLIT by `srcR_iteB (inR_of_noPrim rfl)`;
- **y3R (block 3):** the same, with `ite not[cmp4_eq]`, SPLIT by `inR_not_const`;
- **y9R at t = 0:** its inner guard `(t + 1) − 1 = 0` is decided TRUE.

## The instrument (tools/mk_step_profile2.py → attempts/StepProfileM2b.lean; scored by tools/step_profile2_score.py)
**The header** is bf-346's: the probe's, with `Elab.async false` and `debug.skipKernelTC true`. Every theorem is under
`#count_heartbeats in`.

**The series:**
- **r10:** bf-346's e10, byte-equal and renamed (the determinism control).
- **f0 … f6, ffull:** y2R cut after k steps of vrunRSN's own step, then `all_goals sorry`. ffull is y2R verbatim. 6 is T's arm
  length of m2 b2, read from tools/cut_planner.py.
- **g0 … g6, gfull:** the same for y3R.
- **z0 … z8:** y9R's arm with `(ht0 : t = 0)` as a HYPOTHESIS, t left a variable. The cuts are bf-346's e-series text with `¬t = 0`
  replaced by `t = 0`. 8 is T's arm at t = 0 (cut_planner's decided arm). This shape is NOT of record: a measurement only.
- **y0 … y8, yfull:** the probe's cz (t substituted by the literal 0, of record, green in bf-330), cut the same way. yfull is cz.

## Predictions
| id | prediction | falsified if |
|---|---|---|
| PP1 | **Heartbeats are deterministic here:** r10 reads within 1% of bf-346's e10 (read from logs/bf-346.log by the scorer). | \|r10 − e10\| > 1% of e10 |
| PP2 | **W(load, 1) is within a factor 2 of the derived 10,717.2:** each of Δf2 and Δg2 lies in [5,358.6, 21,434.4]. | either outside |
| PP3 | **A split is cheap:** Δf6 and Δg6 are each < 5,000. | either ≥ 5,000 |
| PP4 | **A guard decided TRUE costs at most 0.6× the same guard decided FALSE:** Δz6 ≤ 0.6 × bf-346's Δe6 (79,109). `srcR_ite_true` is tried first, so a true guard skips the failed attempt. | Δz6 > 0.6 × Δe6 |
| PP5 | **cz's closed arm is cheaper than the same arm over a variable:** y8 − y0 < 0.5 × (z8 − z0). | y8 − y0 ≥ 0.5 × (z8 − z0) |

**SP1-like guard:** if PP1 fails, PP2–PP5 are reported but void, as in row 611.

**If a cut ERRORS** (a step the stepper cannot take in that shape, e.g. a z-step under `t = 0`), the build reads EXIT=1. Every
prediction that uses that series is UNSCORABLE, never scored from the readings around the error. The error's site is reported. The
z-series is the one at risk: its shape is new.

**What would show this file wrong:** a row edited after the build's log is read; an f/g/z/y body that is not its source's text with
only the pinned changes.
