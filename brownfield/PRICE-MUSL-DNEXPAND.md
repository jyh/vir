# PRICE-MUSL-DNEXPAND — STATUS-vir row 834: musl `__dn_expand` (CVE-2014-3484), what T needs and the route (no Lean)

Written 2026-12-06 by the 204th vir head on local branch `brownfield-layer`, after SURVEY-S2B-EIGHTH (row 833) recommended the
function and route (B). Every T reading below is MEASURED: T = tools/llvm2s1.py at a60d55d0 in its 16 default modes
(tools/t_modes.py), the raising line by object-MUSL/t_site.py (a trace hook; its limit is printed with each verdict). Commands:
object-MUSL/CMD.txt; outputs: object-MUSL/run_t.out, run_t_834.out and the T-*.out files.

## 1. What T says (measured)
| variant (object-MUSL/) | what it is | T, accepted of 16 | first refusal (default mode) |
|---|---|---|---|
| dn_expand.c | v1.1.1 under D1 (2 lines dropped: `#include "libc.h"`, `weak_alias`) | 0 | llvm2s1.py:583 "ptr slot p holds two regions" |
| dn_expand_fixed.c | v1.1.2 under D1 | 0 | :583, the same |
| dn_expand_a.c | route (A): the message as `(base, n, off)`, `end` and `src` locals | 0 | :693 "a pointer used as a value" at `icmp eq ptr` (`p==end`, :9) |
| dn_expand_fixed_a.c | route (A), fixed | 0 | :1186 `phi i32` (the fixed file's `space > 254 ? 254 : space`) |
| dn_expand_a2.c | (A) + a STAND-IN for rule B2 (the two equalities as in-region differences) | **8: every layer mode** | non-layer modes: the bitwise `and` (as for every masking program) |
| dn_expand_fixed_a2.c | the same, fixed | 0 | :1186 `phi i32` |
| dn_expand_fixed_a3.c | (A) + B2's stand-in + a STAND-IN for rule B3 (the ternary as an `if`) | **8: every layer mode** | non-layer modes: the bitwise `and` |

The stand-ins are C rewrites made only to see past a refusal. They are not proposed objects.

## 2. T's whole gap for this function, both versions: three rules, all in T
- **B1 — one caller region held by several pointer parameters.** T gives each pointer parameter its own region (:553: a promoted
  ptr slot holds ONE region's base). `base`, `end` and `src` point into one DNS message. Under a declared flag (in `--in-tag`'s
  form), `end` and `src` would enter as `(base's cap, n)` and `(base's cap, k)` with `n` and `k` two new integer arguments, and the
  triple's precondition would carry `0 ≤ k ≤ n ≤` the region's length: the caller's contract that the three point into one object.
  **B1 is route (A)'s narrowing moved from the C source into T's reading.** The S1 term is the same shape under both routes; what
  differs is the object: (A) changes musl's signature, (B) keeps musl's text but for D1's two lines.
- **B2 — pointer equality within one region.** `icmp eq|ne ptr` of two non-null pointers is refused today (:690–693, `val`).
  Within one region it is the equality of offsets (C defines it there). Across two regions: refused, as the difference already is
  (:957, "C defines p - q only within one object"). **Needed under BOTH routes.**
- **B3 — an integer phi.** T reads only `i1` phis (row 516, the short-circuit merge, :533–540). The fixed file's ternary is an
  `i32` phi at -O0. The same slot form at the phi's width. **Needed under both routes, for the fixed file only.**
- Past the three, both versions are ACCEPTED in every layer mode (rows a2 and fixed_a3 above). Pointer difference within one
  region (row 535 C5), the moving `dest` and `p`, and the bitwise masks in layer mode are already T's.
- None is an l2 edit (BF2): all three are T's reading of the IR.

## 3. The survey's fallback condition FIRED, and the decision
SURVEY-S2B-EIGHTH said: (B) priced first, "(A) as the fallback if the price shows (B) needs an l2 edit or more than one new T
rule". **(B) needs three new rules (B1, B2, B3), so the condition fired as written.** (A) needs two (B2, B3) and a deviation.
**Decision: (B), an internal choice taken and posted on the bus with both arms (the approval boundary of 2026-08-30: an
internal-facing choice is made, not waited on, and is reversible by a word).** Why the condition is not taken literally:
1. It was written before any measurement, as a guard against an open-ended T design. The measurement bounds (B) at exactly one
   rule more than (A), and shows nothing refused after the three.
2. B1 does what (A) does, inside T, so the proofs downstream are the same; only the statement changes. Under (A) every result
   would carry a declared signature deviation (as the W twin's results carry the tag deviation). Under (B) the C text is musl's.
3. B1 is the memory model's provenance item, the reason SURVEY-S2B-EIGHTH chose this function.
**WRONG IF:** B1 cannot be stated without an l2 edit (the triple's precondition cannot say that three parameters share one
region), or B1's red arm cannot be made to fail against the native oracle. Then (A), with the deviation declared in every result.

## 4. The route and its price (only the T rows and the x86 figure are measured; the rest is an ESTIMATE)
1. **T's three rules, red first** (rows 816–817's form: one selftest arm each whose fixture reads REJECTED before and ACCEPTED
   after; a mutant per rule that reds its arm alone; t_unchanged over every earlier object). Python only, 0 logs.
2. **The native census** (row 835): the overflow class, the hang class, the clamp change (caller space ≥ 255, a 255- or
   256-byte name). ASan -O0, both versions. Python + native, 0 logs.
3. **The S2B stages** by the existing generators (statics, typed lift, CV0/CV): 6–10 logs (PRICE-SUDO-SETCMND-B §4 step 2).
4. **L2:** the fixed file's safety and value; the overflow's refutation by a fault; **the hang's refutation by a cycle** (a run
   that returns to its own state never reaches `ret`; the campaign has no such lemma, so this part is UNPRICED). 15–30 logs.
   [⚠️ ADDENDUM 4: not a Triple refutation. A diverging run satisfies every partial-correctness triple; it is a divergence
   theorem outside Triple, priced at 2–5 logs as stage H in PRICE-MUSL-DN-0B.]
5. **x86** at one closed instance, with the walk: the W twin took 21 logs counted (rows 828, 830, 831: 5 + 12 + 4).
   [⚠️ ADDENDUM 5: those rows are the statements, witness and walk only; W's chain from its L2 value was 37 logs (rows 825–831,
   S12 and stage 3 included). PRICE-MUSL-DN-X86 prices musl's at 21–46.]
**Total 42–61 logs plus the unpriced cycle lemma, an estimate.** [42–67 by ADDENDUM 5, with R–S4's 21 spent.]

## What would show this page wrong
- A T reading above that run_t_834.sh does not reproduce at a60d55d0.
- A fourth refusal once B1–B3 exist in T itself (the stand-ins are C rewrites, so T's own rules could differ from them).
- The clamp change (254 vs 256) or another value change off the two bugs found larger than the census row says.

## ADDENDUM 1 (2026-12-06, the 204th vir head, row 835: RESULTS-MUSL-NATIVE)
- §4 step 2 named the census's three behaviours. It measured four: the overflow, the hang, the clamp (CLAMP) and the fix's
  iteration counter refusing a finite walk v1.1.1 finished (BOUND, found by a constructed case after the random population
  read 0). The last "What would show this page wrong" item FIRED in that sense: a second value change off the two bugs. The
  route is unchanged; the fix packet's item 5 has two classes to state, not one.

## ADDENDUM 2 (2026-12-06, the 205th vir head, row 836: RESULTS-T-DNRULES)
- B1–B3 exist in T (`--one-region base:end,src --ptr-eq --int-phi`). **v1.1.1 is ACCEPTED in all 8 layer modes** and its term
  agrees with the native binary on all 611 census cases (0 disagreements; each overflow a store fault at the native offset).
- **v1.1.2 is refused in all 16 modes at a FOURTH construct:** `%1`, dest's load in `entry`, used in `cond.end` after the
  clamp's phi (an SSA value live across blocks). §1's B3 stand-in clamped in its own statements, so dest was loaded after the
  merge and the construct never appeared. "What would show this page wrong" item 2 FIRED. §2's count is three rules for
  v1.1.1 and **four for v1.1.2**; the fourth (B4, a slot load live across blocks re-read from the state when no store to that
  slot can intervene) is row 837, Python only, 0 logs. The route is unchanged; §4's step 1 grows by that row.

## ADDENDUM 3 (2026-12-06, the 205th vir head, row 837: RESULTS-T-LIVELOAD)
- B4 exists in T (`--live-load`). **v1.1.2 is ACCEPTED in all 8 layer modes**, and with `--one-region base:end,src --ptr-eq
  --int-phi --live-load` both releases' terms agree with the native binary on all 611 census cases (v1 RET 594 · ASAN 4 ·
  HANG 13; v2 RET 611; 0 disagreements). §4 step 1 is DONE at four rules. Next: step 3 (the S2B stages), row 838.

## ADDENDUM 4 (2026-12-06, the 206th vir head, rows 838–839: RESULTS-DN-0A, PRICE-MUSL-DN-0B)
- Stage 0a HOLDS: both hardened terms elaborate and pass the compiler's three source-side checks (bf-941, 1 log).
- **§4 step 4's "the hang's refutation by a cycle" was mis-stated.** `Triple` is fault-freedom plus partial correctness, so
  v1.1.1's diverging run from T2's store satisfies every triple whose precondition that store meets: no Triple refutes it. The
  result is a DIVERGENCE theorem outside Triple (no `Steps₂` from the store reaches a `ret`), from `step₂_det`, `run₂_steps`
  and a new cycle lemma. Measured in T's interpreter: each of v1.1.1's 13 native HANGs is a repeated configuration (period 6
  apps; object-MUSL/dn_cycle.py). Copies of the sentence annotated: §4 step 4 above, SURVEY-S2B-EIGHTH's price list. Not edited:
  the bus (append-only) and kent's digest inputs.
- PRICE-MUSL-DN-0B re-prices steps 3–4 as R + H + S1–S4 = 14–36 logs (no S2B port exists for this function), against 21–40
  plus the unpriced cycle here. [14–30 by its ADDENDUM 1: the copy loop is a near-port of strlcpy's.]

## ADDENDUM 5 (2026-12-06, the 213th vir head, row 847: PRICE-MUSL-DN-X86)
- **§4 step 5's x86 figure left out two stages.** "The W twin took 21 logs counted (rows 828, 830, 831)" counts W's x86
  statements, witness and walk; W's chain from its L2 value ran rows 825–831, **37 logs** (bf-904 … bf-940): S12 2, stage 3 11
  (8 of them the tag dispatch's), X1/X2 5, the witness 12, the walk 4. Step 3 here had priced the typed lift and statics (6–10);
  PRICE-MUSL-DN-0B's re-price folded them into S1–S4, which built none. So no stage priced musl's S12 or stage 3.
- PRICE-MUSL-DN-X86 prices x86 (S12 through the walk) at **21–46 logs**, the route at **42–67** with R–S4's 21 spent. Measured
  there: two of the three parameters (end, src) enter PLAIN in the state tuple, NEW against all 15 x86-chained terms; no new
  stage-3 rule (14 let-bound `ite`s: 10 joins, 4 selects).
