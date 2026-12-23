# RESULTS — STATUS-vir row 613: a second step profile (PREDICTIONS-STEP-PROFILE-2, pinned 97296af)

Scored by the 138th vir head on local branch `brownfield-layer`. The order:
1. the pin, the generator, the scorer and the generated attempts/StepProfileM2b.lean (97296af, before the build);
2. the scorer driven first on three synthetic logs (all-HOLD, all-FALSE, a planted z-series error), each scored as built;
3. **bf-347** (one P2 audit, about 35 min queued behind O95's P1 rounds): `saltbuild EXIT=0`, 0 errors in both orders, 36 readings
   for 36 sites;
4. `logs/step-profile2-bf347.out` (tools/step_profile2_score.py, rc 0).

The readings are elaboration only, in bf-346's units.

## The series (steps by T, read from tools/cut_planner.py)
| k | y2R step | Δf | y3R step | Δg | y9R at t = 0, `ht0 : t = 0` (z) | Δz | cz, t the literal 0 (y) | Δy |
|---|---|---|---|---|---|---|---|---|
| 0 | entry | f0 1,197 | entry | g0 1,214 | entry | z0 1,704 | entry | y0 1,676 |
| 1 | letE | 388 | letE | 393 | ite `t+1 = 0` (2, decided FALSE) | 34,450 | the same | 33,772 |
| 2 | load at `add[x.4, (0,)]` (1 prim) | **7,826** | load at `add[x.4, (1,)]` (1 prim) | **3,159** | letE | 559 | letE | 559 |
| 3 | `.m` ofInt | 504 | `.m` | 528 | load, probe (2) | 18,628 | the same | 18,371 |
| 4 | `.m` sext | 532 | `.m` | 538 | letE | 477 | letE | 497 |
| 5 | `.m` cmp | 516 | `.m` | 534 | store at t (0) | 2,043 | the same | 2,064 |
| 6 | `ite cmp`, SPLIT | **734** | `ite not[cmp4_eq]`, SPLIT | **766** | ite `(t+1)−1 = 0` (3, decided **TRUE**) | **33,386** | the same | 32,984 |
| 7 | | | | | letE | 287 | letE | 333 |
| 8 | | | | | store at `(t+1)−1` (2) | 19,011 | the same | 18,731 |
| full | ffull (two JUMP closes) | 36,199 | gfull | 31,716 | | | yfull (ret close) | 110,938 |

r10, bf-346's e10 rebuilt, reads 211,959 against 211,699.

## Scored
| id | measured | verdict |
|---|---|---|
| PP1 | r10 211,959 against e10 211,699: +0.12%. The readings are deterministic to well inside 1%. | **HOLDS** |
| PP2 | Δf2 7,826 is in [5,358.6, 21,434.3]; **Δg2 3,159 is below it.** | **FALSE** |
| PP3 | A split costs Δf6 734 and Δg6 766 (< 5,000 each). | **HOLDS** |
| PP4 | The guard decided TRUE costs Δz6 33,386 = 0.422 × the same guard decided FALSE (bf-346's Δe6, 79,109). | **HOLDS** |
| PP5 | cz's closed walk, y8 − y0 = 107,311, equals the variable walk z8 − z0 = 108,841 within 1.5%. It is not under half. | **FALSE** |

## What it changes in the cost table (RESULTS-STEP-PROFILE; the weighted planner is NOT re-scored)
**Three of the planner's assumed classes were too high:**
- **A one-prim load costs 3,159 to 7,826**, not 10,717.2. The doubling rule fits p2 → p3 (about 2×) but not p1 → p2 (3× to 7×). A
  bare slot costs about 2,000.
  - Read off the table: cost jumps when an operand reaches TWO prims. This is a reading of two points, not a fit.
- **A split ite costs about 750**, not the assumed 1,809. It is cheap, as `inR_of_noPrim rfl` is.
- **A guard decided TRUE costs about 0.42× the same guard decided FALSE** (33,386 against 79,109 at p3). This is consistent with
  `srcR_ite_true` being tried first: a false guard pays for a failed attempt.

**A closed operand gets no discount.** cz, with t the literal 0, costs what the arm costs over a variable with `ht0 : t = 0`.
- PP5 predicted a discount and is FALSE.
- So the 136th head's cz (green) and y9R's `t ≠ 0` arm (red) differ by WHICH guards are decided which way, and by the depth-3 probe
  on the false side. They do not differ by numerals.

**The close of a two-leaf block** (two JUMPs, each `first | exact jR … | exact jR …`) costs 24,502 (y2R) and 24,584 (y3R), against
bf-346's one-leaf close of 10,418. That is about 12,000 per leaf.

**The fitted arms move little.**
- **z-series steps 1, 3, 5 and 8** (the same kinds as e-series steps 1, 3, 5 and 10) cost 34,450, 18,628, 2,043 and 19,011, against
  41,375, 22,090, 2,163 and 22,522. That is 5.5–16.7% lower. The context differs: `ht0 : t = 0` against `¬t = 0`.
- **Spread:** a class's spread across contexts is about ±15%. Any weight table read from these two profiles carries it.

## Limits
- One program, one stepper (vstepRSN). The kernel is excluded. Each new class is measured at n = 2 at most.
- The weighted planner's verdicts (row 612) stand as scored. Its p1 and split weights were too high. No positive or negative of
  row 612 was within those weights' error of θ:
  - the margins were 142,757 under and 235,894 over;
  - a block's p1 loads would lower it, not raise it.
- A re-scored planner would be a new pin, never an edit of row 612.
