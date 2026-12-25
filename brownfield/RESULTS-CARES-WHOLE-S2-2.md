# RESULTS-CARES-WHOLE-S2-2 — STATUS-vir row 792 S2-2: the whole's outer label loop and length test, scored

Written 2026-12-06 by the 186th vir head on local branch `brownfield-layer`. Predictions: PREDICTIONS-CARES-WHOLE-S2-2, pinned at
9af2990 before any build. Three logs: bf-706 (EXIT=1), bf-707 (EXIT=0), bf-708 (EXIT=1, the red file as predicted).

## Verdict
**The whole function's label loop is proved over its hardened term.** That is the outer loop `o19W` (b19), its length test `v31W`
(b31) and, from S2-1, the inner loops `c23W` and `c34W`. They are ported from the hardened writer's o4V, v16, c8V and c19V with
the writer's tactic text, under counted edits.
- The writer's own return is replaced by an abstract post.
- Its exits are replaced by continuations:
  - **Hfail**: block 55 with retval 8 and the heap holding Out;
  - **Hok**: block 46 with the heap holding P, where Out = P ++ [0].
- The whole's four exit blocks (w21, w32, w43, w45) are read from T and stepped.
- bf-707 is green: all six theorems on [propext, Classical.choice, Quot.sound], built in 3.8 s.
- **One statement change.** `o19W` carries the premise `0 ≤ m`. The writer derived it from `t ≤ m`, which under the header shift
  is `t ≤ m + 12` and no longer implies it (bf-706).
- **2 of 6 predictions HOLD; 4 are FALSE:**
  - WS22-2 as pinned;
  - WS22-3, the error's location;
  - WS22-5, the log count;
  - WS22-6 as worded.

## Scoring
| id | verdict | the measurement |
|---|---|---|
| WS22-1 | **HOLDS** | At HEAD the generator regenerates GreenCaresWholeJV2 and its Red twin (`--v2 --red`), and the S2-1 pair (default mode), `cmp` 0 each. The generator as pinned (`git show 9af2990:…`) regenerates both pinned S2-2 objects, `cmp` 0 each. |
| WS22-2 | **FALSE as pinned** | bf-706: `saltbuild EXIT=1`, ONE error, at `o19W`'s `have hm : 0 ≤ m := by omega` (:89:26). w21, w32, w43, w45 and v31W were green. The writer derives `0 ≤ m` from `0 ≤ t → t ≤ m`; under K that premise reads `t ≤ m + 12`, which does not imply it. S2-1's predictions named this case in advance ("an omega obligation that needs t and m at the writer's offsets"). The fix (c0fc518) is three exact edits in the generator: `0 ≤ m →` in o19W's chain, its intro `hm0`, and `(by omega)` at the induction call (m′ = p″ + 1). It is a STATEMENT change, the premise the whole's invariant needs. bf-707 is then green: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`, all six on the standard three axioms. |
| WS22-3 | **FALSE as worded** (its first half holds) | Every continuation closed by `rfl` after the writer's own `subst`, and Hok's `|P| = t` was discharged by `hWt` and `hP`: bf-707 green. But bf-706's first error was NOT at one of the 7 edited call sites. It was inside text the port left alone, whose premise the K edit had changed. |
| WS22-4 | **HOLDS** (the red build is bf-708, since bf-706 took the id the pin named) | `saltbuild EXIT=1`, exactly 4 errors in both orders, ONE each at its `exact jWj H` line: w21_8 (:51), w32_8 (:58), w43_46 (:93), w45_46 (:100). The eight others carry 0: the `_g` twins, w43_8, w45_8, w21_46 and w32_46. |
| WS22-5 | **FALSE** | 3 logs (bf-706, bf-707, bf-708) where 2 were predicted. **S2 in all: 6 logs (bf-703 to bf-708), the top of its priced 2–6.** |
| WS22-6 | **FALSE as worded** | `git diff --name-only --diff-filter=MDR 9af2990..c0fc518` lists 2 files, both edited by the bf-706 fix: GreenCaresWholeJV2.lean and the generator. A fix after a pin always edits a pinned object, so the wording could not hold once a fix was needed. What it was for: `9af2990^..c0fc518` lists exactly ONE file, the generator, the only pre-existing file the pin named as modified. |

## The whole's label loop, as proved (for S3 and S4)
- **The loops.** `o19W` holds from b19 with q's offset `t = |P|` (P is everything written so far, the header first), name's
  offset m, `0 ≤ m`, `t ≤ m + 12`, room `z + 2 + 12 ≤ Lc`, and `P ++ (encW (bsR name fn z m)).1 = Out`, `(encW …).2 = Ok`. It
  calls `c23W` (b23), `v31W` (b31) and `c34W` (b34), and through them every block from b19 to b45.
- **The exits a caller supplies.**
  - **Hfail** (b21, b32 → b55, retval 8): for P = Out, Ok = false. S4 discharges it by `w55`, with the post `bv32 8`, the heap
    and the cells as they are.
  - **Hok** (b43, b45 → b46): for Out = P ++ [0], Ok = true, |P| = t. S3's b46 lemma, the root 0 and the question, discharges
    it.
- **Not yet proved.**
  - b15–b18, the "." test and `q += 12`: the writer's v0V analog, two DIFF blocks by hand, now with S3's header blocks.
  - b0–b14 and b46–b54: S3.
  - The claim: S4.

## Files
- `tools/mk_cares_whole_s2.py` (`--v2`), `Brownfield/GreenCaresWholeJV2.lean`, `Brownfield/GreenCaresWholeJV2Red.lean`;
- logs/bf-706.log, bf-707.log, bf-708.log, with home paths redacted.
