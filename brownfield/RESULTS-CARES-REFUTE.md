# RESULTS — row 709 step 3: p1 (c-ares 1.11.0) refuted in the term at the census witness `\.` (PREDICTIONS-CARES-REFUTE, pinned at 3094f13)

Scored 2026-12-04 by the 165th vir head on local branch `brownfield-layer`. Proof: Brownfield/RefuteCares.lean (114 lines),
green at **bf-362** (7be9b1d; `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`, 0 warnings in the file), on the first
build. Reds pinned at bef1da8 (attempts/CARES-REFUTE-REDS.md) and run as bf-363..365. **Score: 8 of 8 HOLD.**

## Verdicts
| id | verdict | the reading |
|---|---|---|
| CR1 | **HOLDS** | `p1C`: kernel `runIR 800` of `tl_cares_encode_mc 3 0` from `wst bC LqC` is `stuckAt 3 2`, the movechk probe of q0[2]. `p1_refuted`: `¬ Triple (RegionAt 0 3 (byteF bC) ∗ RegionAt 3 LqC 0) (raiseT (tl_cares_encode_mc 3 0)) Q` for every Q, by `refute_of_stuck` (the source writes `bC.length` for 3). |
| CR2 | **HOLDS** | `roomsC`: p1's count term finishes with `bits 32` LqC = 2 (`doneB32L`) and p2's size term with `bits 64` LpC = 4 (`doneU64`), from the same store. |
| CR3 | **HOLDS** | `controlsC`: p2's writer from `wst bC LpC` and p1's writer from `wst bC NeedC` each finish with `bits 32` 3 = NeedC. |
| CR4 | **HOLDS** | `p2C`: p2's writer from `wst bC LqC` is `stuckAt 3 2`; `p2_refuted_p1room` refutes every triple for it in p1's room. |
| CR5 | **HOLDS** | `CaresRoom tl_cares_encode_fixed_mc 2` is cares_fixed_safe as an `example`; `room0_false_p1 : ¬ CaresRoom tl_cares_encode_mc 0` and `room0_false_p2 : ¬ CaresRoom tl_cares_encode_fixed_mc 0`, each by `\.` with its four side conditions by `decide`. |
| CR6 | **HOLDS** | `git diff b018b25 HEAD` over Refute, RefuteUnesc, TLRefute, GreenCaresSafe and GreenUnesc1: 0 lines. New: `CaresRoom`, one bits-64 checker (`doneU64`), 0 helpers. The S1-acceptance lemmas (`frag_w1/2`, `lift_w1/2`) and `preQ` are the same kinds as RefuteUnescD6's `frag_pp`, `lift_pp` and `preV1/2`, which DR5 did not count as helpers either. 114 lines ≤ 160. **4 builds** (bf-362 green, bf-363..365 reds) ≤ 5, each at P2 through ../saltbuild.sh. All 8 `#print axioms` lines: `[propext, Classical.choice, Quot.sound]`. |
| CR7 | **HOLDS** | Each red `saltbuild EXIT=1` with ONE error at its pinned line, `Tactic decide proved that the proposition … is false`: A (stuck index 3) at :47, B (count LqC + 1) at :54, C (p1 in p1's room claimed `doneB`) at :62. 0 errors elsewhere. The predicted `sorryAx` axiom lines also held: A 3 (p1C, p1_refuted, room0_false_p1), B 1 (roomsC), C 1 (controlsC). |
| CR8 | **HOLDS** | T at 736ada1 (`git diff` empty) regenerates TL_cares_encode_mc, TL_cares_count_mc and TL_cares_size_fixed_mc EQUAL; the tool regenerates CaresWit.lean EQUAL. Control: one byte appended reads DIFFER. |

**The kernel and T's interpreter agree on all six runs** in the pin's table (both stuck runs at (cap 3, 2), the four finished runs'
values). The kernel's step counts are not read; fuel 800 covers the interpreter's largest, 659.

## What it says (narrowed form, D1–D6)
- **CVE-2016-5180 in the term, from p1's own code:** at `\.`, p1's count term gives a room of 2, and p1's writer term in that room
  has no triple of any kind. The writer needs 3 bytes. The kernel derives both numbers from T's terms; neither is typed in a
  proof.
- **The fix is in the size, not the writer:** p2's writer sticks in p1's room at the same probe, and finishes in p2's room. So
  cares_fixed_safe's room hypothesis cannot be weakened to `z + 0` for either writer. Weakening it to `z + 1` is not refuted
  here: at `\.` a room of 3 is enough.
- **Where T faults:** at the probe of q0[2] (a READ, at `q++`), one step before native's WRITE of q0[2], at the same offset
  (RESULTS-CARES-NATIVE CN3).

## Disclosures
- The pin's interpreter table gives Lu = 2 for the two size runs. The tool ran those two with Lu = 1, and the kernel with LqC =
  2. Neither size term takes q0, so the room is unreachable from them and the two runs are equal. No verdict depends on it.
- CR7 (c) as pinned says "claimed to finish, `doneB`". The mutant does exactly that to CR3's second control, in one line: its
  room LqC in place of NeedC, and `doneB` in place of `doneB32L … NeedC`.
- The green came on the first build. The reds are what show the decides can fail: each fired at its own line.
