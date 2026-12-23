# RESULTS-CARES-WHOLE-S3C-2D — STATUS-vir row 792 S3c-2d: the question's tail and the OPT record, proved and scored

Written 2026-12-06 by the 188th vir head on local branch `brownfield-layer`. Predictions: PREDICTIONS-CARES-WHOLE-S3C-2D, pinned at
3a82612 before any build of its objects. Two object logs: bf-752 (EXIT=0) and bf-753 (EXIT=1, the red).

## Verdict: 5 HOLD, 1 FALSE (WS3C2D-3, the red's sites)
- `endW` steps block 46 from the label output P, |P| = q. The root 0, the type and the class are appended past P (`put_app_j`),
  so each continuation holds the EXACT heap `put call (P ++ [0, b0, b1, b2, b3]) g`. b0 to b3 are named by their spec, and
  q' = q + 5. H47 takes max_udp_size ≠ 0, and H52 takes = 0.
- `optW` steps block 51 from opt47W's exact H51 state. The OPT record's four bytes go INTO the memset's zeros (`put_set_k`), so
  H52 holds `put call (P ++ [0, 0, 41, b0, b1, 0, 0, 0, 0, 0, 0]) g` with q' = q + 11.
- Every block of the whole is now proved. S4 composes them against `CWS.query`.

| id | verdict | the measurement |
|---|---|---|
| WS3C2D-1 | **HOLDS** | Both files regenerate `cmp` 0, and so do the other seven modes' 14 files (16 of 16). |
| WS3C2D-2 | **HOLDS** | bf-752: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`. All eight theorems print [propext, Classical.choice, Quot.sound]. |
| WS3C2D-3 | **FALSE as pinned** | bf-753: `saltbuild EXIT=1` and exactly 5 errors, as pinned, but one at a line the pin did not name (below). |
| WS3C2D-4 | **HOLDS** | 2 object logs: green at the first build. |
| WS3C2D-5 | **HOLDS** | `git diff --name-only --diff-filter=MDR 3a82612^..3a82612` lists exactly `brownfield/tools/mk_cares_whole_s1.py`. The pin is the last object commit. |
| WS3C2D-6 | **HOLDS** | bf-752 has 0 lines matching `heartbeat`, `deterministic` or `timeout` (case-insensitive). The planner flags both blocks (b46 439,535 / 599,593, b51 419,109 / 579,167), but the probe-read folds step each one under the default limit. |

## WS3C2D-3, site by site
| mutant | pinned | measured |
|---|---|---|
| `endW_type` | 2, at :30 and :32 | **2, at :30:60 and :32:60**: `Application type mismatch`. The pin's parenthetical named b0's `tc_hi _`. The failing argument is b1's `tc_lo _`: the expected type fixed b0–b3 from the goal first, so the high-byte claim meets the low-byte proof at b1. |
| `endW_root` | 2, at :47 and :49 | **2, at :47:15 and :43:255.** :47 is a `(deterministic) timeout at isDefEq`. :43:255 is the declaration's `by`, a `timeout at «tactic execution»`. The budget is per declaration, so the first leaf's timeout spent it and the second leaf (:49) never ran. |
| `optW_type` | 1, at :59 | **1, at :59:13**: a `(deterministic) timeout at whnf`, not a mismatch. |

- **The finding.** A mutant whose claim differs INSIDE the heap list (a length in `endW_root`, a literal in `optW_type`) does
  not fail fast. The first-order unification of the two `put call (P ++ …) g` fails, and isDefEq falls back to unfolding `put`
  and its `List.getD` until the heartbeat limit. A mutant whose claim differs in a byte's EQUATION (`endW_type`) fails as a
  cheap type mismatch at that argument.
  - A heap-shaped mutant reds by TIMEOUT, so it can witness only that its leaf does not check. Its error site is the first
    leaf; every later leaf moves to the declaration's `by`.
  - Pin such a mutant's site as "the first leaf, then the `by`", or give it one leaf per declaration.
- All three mutants are refused, so the red's purpose holds: each statement change is caught by the build. The sites are
  scored as measured.

## What remains of row 792
- **S4**: the claim against `CWS.query`. Compose w0W → l1W → w4/w4n → w6W/hdr6W → hdrW → dotW → o19W.
  - Hfail = w55 at `bv32 8`.
  - Hok → endW, then either:
    - H47 → opt47W → optW → w52 → w53 or w54 → w55; or
    - H52 → w52 → ….
  - S4 owes the premises' derivations:
    - the byte facts;
    - `byt name fn 0 = 46 → 1 < Ln` from NoZ;
    - the room `Lc = z + 2 + 12 + 4 (+ 11)`;
    - `0 ≤ m`.
