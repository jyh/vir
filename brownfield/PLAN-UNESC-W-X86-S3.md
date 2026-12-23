# PLAN-UNESC-W-X86-S3 — STATUS-vir row 827, stage 3: SrcInRange for sudo set_cmnd's FIXED W twin, read from T's term before any Lean

Written 2026-12-06 by the 199th vir head on local branch `brownfield-layer`. **No Lean was run for this page.** It is the block
map row 801's plan was (PLAN-CARES-WHOLE-X86-S3), for W's 29 blocks. Every figure in §5 is an ESTIMATE. **Every result this plans
names the helm's condition (@130,049,419): under `--in-tag` the caller's pointer array holds TAGS (0 NULL, j the caller's string
s_j), not addresses, at x86 too, so the program is not byte-for-byte sudo's caller.**

## 1. The instruments (this head)
- **tools/block_map.py** and **tools/cut_planner.py** now pass T's `--in-tag K` and `--ret-heap` (cut_planner's new `flag_argv`
  renders `--in-tag` with its K). Six earlier outputs are byte-identical before and after the edit (`cmp` 0): block_map on the
  c-ares whole, `weighted_planner --price cares_whole_j`, weighted_planner's scored run, its `--selftest` (7 of 7, W7 now over W
  too), cut_planner's run and its `--selftest`.
- **W registered for pricing** in cut_planner.EXTRA as `unesc_w_fixed_j` (W0A's flags); CP1 IDENTICAL to TL_unesc_w_fixed_mcvj
  (68,757 B). `logs/weighted-planner-unesc-w.out`; `logs/block-map-unesc-w.out` and its `.summary.out`.
- **tools/block_tree.py** (new): every block WHOLE, a joined letE's bound code walked too (block_map stops at `letE x := ite`,
  so a dispatch's loads and indices are not on its page). `logs/block-tree-unesc-w.out` (all 29). Cross-checked against a scratch
  reader on blocks 3 and 19 (31 and 19 lines, `cmp` 0); an unregistered name is refused rc 5.
- **The dispatch population, from that log:** 33 arm loads = 11 dispatches × 3 (letite_census's 11). In every dispatch the two
  live arms (s1, s2) index the SAME offset expression and the third arm indexes `-1` (an awk keyed by the binder name reads 10
  names, 10 same, 0 differ, 0 third arms not `-1`; `34_raw` occurs twice in b22, both at `x.5` on the page).

## 2. The state and the blocks (slots: x.1 size, x.2 d7 (both w64), x.3 av, x.4 to, x.5 from, x.6 retval (Int); x.7–x.10 the caps NewArgv, call, s1, s2; x.11 retval's NULL flag; x.12 from's TAG; x.13 the constant 0)
| blocks | what | Int offsets touched |
|---|---|---|
| b0 | av := 1 (guard on 0 + 1 closed; probe NewArgv[0]) | NewArgv at 0 |
| b1–b6, LOOP 1 | b1 loads the tag NewArgv[av] (≠ 0 → b2, else b7); b2 d7 := 0; **b3–b4 the strlen loop**: b3 loads the tag again and reads s_tag[0 + toIntS d7] through the DISPATCH (+ its poison join), b4 d7 += 1 (bits); b5 size += d7 + 1; b6 av += 1 (guard decided, probe NewArgv[av]) | NewArgv at av; s_tag at toIntS d7 |
| b7–b10 | b7 `ite cmp` and b8 `ite (False,)` both SPLIT (a constant test: b8's dead arm is still an obligation, a seat card); b9 the NULL return's flag → b28; b10 av := 1, to := 0 | NewArgv at 0 |
| b11–b26, LOOP 2 | b11 loads the tag NewArgv[av] into x.12, from := 0 (≠ 0 → b12, else b27); **b13–b22 the unescape loop**: b13 reads from[0] (dispatch), b14 from[+0] == '\\', b15–b18 from[+1] (four dispatches), b19 from += 1 (guard decided, a DISPATCH probe at from), b20 the size test on bits, b21 the NULL return, **b22** (guard decided; a dispatch probe at from, a dispatch read at from, its poison join, the guard on to + 1 decided, call's probe at to, a store at call[to]; to += 1, from += 1) → b13; b23 size test; b24 NULL return; b25 call[to] := ' ', to += 1 (guard decided, probe); b26 av += 1 | NewArgv at av; s_tag at from, from + 1; call at to |
| b27 | `*--to = 0`: the guard `to − 1 = 0` is NOT decidable from context (to = 1 and to ≥ 2 both reach it) | call at to − 1 |
| b28 | `ret (false, 0)` or `ret (true, retval)` on x.11 (split) | — |

## 3. What stage 3 must carry
- **The invariant.** 0 ≤ av ≤ La, 0 ≤ to ≤ Lc, 0 ≤ from ≤ 2^60, with La, Lc, L1, L2 ≤ 2^60 (the c-ares whole's `Ln ≤ 2^60`
  form). The tag (x.12) is a loaded cell and is never bounded: it only meets `eq` tests, whose results are Bools.
- **av and to re-establish their bounds from PLAIN loads** (SrcRS's `srcR_ldR`): every `+1` of av (b6, b26) and of to (b22, b25)
  is preceded in the same block by T's movechk probe at the old offset (a seat card), so `0 ≤ v < L` then `v + 1 ≤ L`.
  The guard `v + 1 = 0` is decided false from `0 ≤ v` by vstepRSN's deciding rules.
- **from and d7 re-establish theirs only through the DISPATCH**, and S3a's `srcR_disp` gives its rest NO fact about the index
  (its `hrest` is at every integer, SrcR's `srcR_ld` form). That is enough for b13–b18 (from is not moved there) and NOT for b19 and
  b22 (from + 1 computed after a dispatch probe) nor for the strlen loop, whose MEASURE must come from the read's bound (d7 is a
  w64 that the dispatch alone does not stop). **So stage 3 needs one more generic rule, `srcR_dispR`**: `srcR_disp` with the load
  facts KEPT (SrcRS's own step from `srcR_ld` to `srcR_ldR`): σ.R = R, the arms' caps p₁, p₂ with R.lookup pᵢ = some mᵢ, their
  indices evaluating to j₁, j₂, the third arm's index a negative constant (it never returns: SrcRJ's `opStep_load_neg`), and the
  rest proved under `(0 ≤ j₁ ∧ j₁ < m₁) ∨ (0 ≤ j₂ ∧ j₂ < m₂)` at every integer. Built from S3a's `ldArm_ret` with SrcRS's
  `load_bound`. Its stepper twin: `vstepRSNJGD` with `srcR_dispR` tried first (and `srcR_disp` kept as the fallback).
  A rejected alternative, kept as the fallback: from ≤ 2·to (+1 after b19) bounds from relationally (to advances by 1 whenever
  from advances by 1 or 2), but it gives the strlen loop no measure.
- **The loops, by strong induction** (SrcWj1/SrcWj2's form): loop 1 and loop 2 on (La − av).toNat; the strlen loop on
  (2^60 − d7.toNat) through SrcWj2's `toNat_inc64` and `toNat_lt_of_idx` (the dispatch's index is `0 + toIntS d7`, that lemma's
  exact shape); the unescape loop on (Lc − to).toNat (every pass through b22 moves to after call's probe).
- **b27** is split by hand (`to = 1` or not) before the stepper; each case's guard is then decided.
- **Region facts per block, not per section**: srcR_ldR's `rfl` assigns the cap before its `by assumption` runs (a `by` block is
  elaborated last), so two lookup facts in one context should be harmless; the S3b0 red-first arm measures it, and per-block
  hypotheses are the fallback.
- **The flagged block.** b22 reads WALKED 305,746 (θ 200,000, decl ≥ 2; 5 joined letEs). Its else arm can be cut after the
  dispatch PROBE (`mc2_if_end39`, which the tail does not read: a seat card). The planner DECIDES a dispatch's tests
  (its costlier arm only) where `srcR_dispR` SPLITS them and walks three arms, so its figures are a reading of the wrong rule
  there (declared): profile b22 on a dry attempts copy (`#count_heartbeats`, async off) before the pin.
- **What is NOT redone.** S12 proved `uw_frag_eWv'`, `uw_frag_typed` and `uw_lowerT_link`, so the typed transfer is
  `ST.srcInRange_transfer` (SrcWj5's `wj_srcInRange_typed` form), and `uw_compile_noovf`'s hsrc is then discharged.

## 4. The order
| step | what | logs (ESTIMATE) |
|---|---|---|
| S3b0 | `srcR_dispR` + its stepper twin (S2B/SrcDispR.lean, hand-written, names no program), RED FIRST: a witness whose rest computes `j + 1` under a bound only the kept facts give, red on S3a's stepper; plus two lookup facts in one context | 2–4 |
| S3b | the frame `SRU` (sWv's 12 slots, splitN 56, default 28) and the 29 block lemmas, generated by a script from block_tree's reading; the four loops; b22 cut if the profile says so | 3–7 |
| S3d | from the top (`eWv'_eq`), the typed transfer, and `uw_compile_noovf` with hsrc discharged under La, Lc, L1, L2 ≤ 2^60 | 1–2 |
| | total | 6–13 (PRICE-UNESC-W-X86 §3: 6–14) |

## What would show this plan wrong
- A dispatch whose arms' indices differ in a way `(0 ≤ j₁ ∧ j₁ < m₁) ∨ (0 ≤ j₂ ∧ j₂ < m₂)` cannot use (in W both arms index
  the same offset expression in every dispatch: block_tree's page).
- omega not splitting the disjunction in the rest's hypothesis (then the rule states one bound on `max`).
- `by assumption` picking the wrong lookup fact when two are in context (then the facts go per block).
- A block over θ that the profile did not flag (then a cut after the first binding the tail does not read).
