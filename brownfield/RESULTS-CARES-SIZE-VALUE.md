# RESULTS — row 709 step 6, S6a: p2's SIZE function's VALUE at L2 (PREDICTIONS-CARES-SIZE-VALUE, pinned at 22281b6)

Scored 2026-12-04 by the 166th vir head on local branch `brownfield-layer`. Proof: Brownfield/GreenCaresSizeV.lean (148 lines),
green at **bf-385** (`saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`). Reds pinned at 420904b (attempts/CARES-SIZE-REDS.md),
run as bf-386..388. **Score: 3 of 6 HOLD (SZ1, SZ2, SZ6); SZ3, SZ4 and SZ5 FALSE as written.**

**THE RESULT: `cares_size_value` PROVED.** c-ares 1.12.0's `strlen(name) + 2`, over T's unmodified `--movechk` term, from name's
first zero at z with z < 2^63, returns the word `ofInt 64 (z + 2)`, name unchanged. Axioms `[propext, Classical.choice,
Quot.sound]` (its loop z1 too).

## Verdicts
| id | verdict | the reading |
|---|---|---|
| SZ1 | **HOLDS** | The claim's hypotheses are exactly hz0, hzL, hzero, NoZ and z < 2^63. Axioms the three. |
| SZ2 | **HOLDS** | z < 2^63 is read at ONE site, block 1's `toIntS` step (:87): R1′, which clears it there, gives exactly ONE error at :87 (bf-388). NoZ is read only at the loop's zero exit (`absurd hz (hnz c hc0 h)`). |
| SZ3 | **FALSE as written (lines)** | 0 library lines holds. **148 lines > 130.** The draft committed beside the pin already had 147, so the row was false at its own freeze: I did not read it against its object (a seat card names exactly this). |
| SZ4 | **FALSE as written** | The first build, bf-383, had 6 errors from ONE cause at an UNNAMED site, mine: `dec_false` is GreenUnescV1's and the file did not import it, so the `open Brownfield.SU (bv dec_false)` failed whole and everything downstream of `bv` mismatched. The second, bf-384, had 2 errors at a NAMED site (the byte read-back: my hb/hz at width 8 against T's `Width.w8.n`). |
| SZ5 | **FALSE as written** | **6 builds > 5** (bf-383, bf-384 red; bf-385 green; bf-386..388 reds); 3 to green as predicted. **R1 did NOT fire** (bf-386 EXIT=0): its mutant removed only an explicit conversion, and `omega` read `hz63 : z < 2 ^ 63` from the context, so the mutant never reached the axis. R2 fired as pinned (bf-387: ONE error at :128). **R1′** (`clear hz63` first), pinned in an addendum before its run, fired as pinned (bf-388: ONE error at :87). |
| SZ6 | **HOLDS** | At `\.` the claim instantiates with every hypothesis proved in place (a closed `example`), and `BitVec.ofInt 64 (zC + 2) = BitVec.ofNat 64 LpC` by `decide`: 4, step 3's value from T's interpreter (RefuteCares.roomsC). |

## For step 6
S6a gives p2's room as a theorem. Next is S6b, p1's count's value (cares_count, `int len`, its nsw adds), which also checks
ERRATUM E1's count sentence (E1a).
