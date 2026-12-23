# STATUS-vir row 534, stage 3: adler32_z's VALUE through NMAX's two loops — scored (PREDICTIONS-ADLER-VALUE-3 VC1–VC5)

Written 2026-12-01 by the 117th vir head on local branch `brownfield-layer`. The predictions (0f0da8d) precede every stage-3 proof
and mutant in the tree. The writer is also the builder. **A non-author read is OWED.**

**The result:** `x16`, blocks 16–20 (`while (len >= NMAX)` with its DO16 `do`), over T's unmodified term, on [propext,
Classical.choice, Quot.sound] at the default limits (bf-116). From any state satisfying the congruence invariant at block 16, the
triple holds, given block 21's triple as the premise `H21` (stage 4 proves it). **The price's named risk (DO16) DID materialize**,
as a heartbeat cost and not as an omega failure: x18 with two DO16 trips inline timed out (bf-115). One lemma per block entry
(`x18body`, a single trip) fixed it with no raised limit. VC1 is FALSE as written; VC2–VC5 HOLD.

## The builds (3, all P2, each on committed sources, each log gated on 0 home-path hits)
- **bf-115 EXIT=1** (sources 80b1878; it also builds GreenStep on committed sources, which closes READ-534 N6):
  - GreenStep is green (`loop_st`, `green_st`, three axioms), and `inv_step` is green on [propext, Quot.sound].
  - ONE error, at x18 :75, "(deterministic) timeout … maximum number of heartbeats (200000)". Heartbeats are per declaration, and
    x18 held TWO DO16 trips, one in its zero case and one in its succ case. Each is a 16-load vrun plus a 16-step chain.
- **bf-116 EXIT=0, GREEN** (sources 6eef210): `x18body` takes ONE trip into block 19, with the continuation as a hypothesis, and
  both of x18's cases call it. `x16` and `inv_step` print the standard axioms (inv_step a subset). 0 `set_option`.
- **bf-117 EXIT=1, mutant M5** (attempts/AdlerV3Mut5.lean, a one-line sed: inv_step's `j < js + 7000` becomes `< js + 8000`).
  ONE error, at :36:13, inv_step's s2-bound conjunct. Its callers prove the relaxed side condition.

## What the proof is (GreenAdlerV3.lean, 134 lines)
- **`InvV f b a0 b0 js j ad s2`:**
  - `ad ≡ a0 + sumA f b j` and `s2 ≡ b0 + sumB a0 f b j` (mod 65521);
  - `ad ≤ 65535 + 255 (j − js)` and `s2 ≤ 65535 + 2,000,000 (j − js)`.
  - It holds at entry for ANY a0, b0 ≤ 65535.
- **`inv_step`** is one byte, while `j < js + 7000`. M5 shows the constant is load-bearing: the s2 bound's slack runs out at 7586,
  and NMAX keeps j − js ≤ 5551.
- **`inv_mod`** is block 20's two urems; the invariant restarts at js = j with both values < 65521.
- **A DO16 trip** is `repeat (refine inv_step _ (by omega) (by omega) (by omega) ?_)`. The unifier walks the term's 16 nested
  adds (`Bin.add.ap`, the zext widths, and the offsets `o + i` against `↑(j + i)`), and omega closes the 48 side conditions.
  There is NO 16-byte arithmetic lemma.
- **`x18`** (induction on n) and **`x16`** (strong induction on la, as safety's b16). At block 16 the invariant carries
  "reduced, or la ≥ 16", so a `la = 0` exit to block 21 is known reduced.

## Scores
| id | result | verdict |
|---|---|---|
| VC1 | The 16-load trip does close by 16 applications of the one-byte `inv_step`, with no 16-byte lemma and no `set_option`. But its falsifier includes "a timeout", and **bf-115 timed out** (two trips in one declaration). The fix is a per-block lemma (`x18body`), not a raised limit. | **FALSE** (as written) |
| VC2 | `x16` is on the three axioms (bf-116). Its only premises are the invariant at entry (which any a0, b0 ≤ 65535 meets), the reduced-or-la ≥ 16 disjunct, and `H21`. | **HOLDS** |
| VC3 | 134 lines ≤ 220. AdlerSpec, StepperV, GreenAdlerV1 and V2 are unchanged since d7b8ece (`git diff --stat` empty). | **HOLDS** |
| VC4 | M5 has one error, inside inv_step at the s2-bound conjunct, and its callers elaborate. | **HOLDS** |
| VC5 | 3 builds (bf-115 … bf-117) ≤ 12, all `ticket P2`, each on committed sources (80b1878, 6eef210, then the M5 commit). | **HOLDS** |

## Findings
- **F1 (the price's open risk, measured):** DO16 costs heartbeats, not omega. One trip fits the default 200,000 heartbeats; two in
  one declaration do not. So the stepper's "one lemma per block entry" discipline is also a heartbeat budget. Stage 4's tail-16
  loop (block 24) gets the same per-trip lemma from the start.
- **F2:** the value invariant across a MOD is a CONGRUENCE with linear bounds since the reduction. omega carries `x % 65521`
  facts through each byte (quotient variables), so no modular-arithmetic lemma was needed.

**What would show this file wrong:** a score that does not re-drive from bf-115 … bf-117, or a mutant that is not a one-line sed of
GreenAdlerV3 at 6eef210.
