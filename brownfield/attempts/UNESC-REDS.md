# Row 543 stage 1 (PREDICTIONS-SUDO-TRIPLE-1 SU5): the three reds, pinned to their lines AFTER the green (bf-149) and BEFORE any run

Each mutant is Brownfield/GreenUnesc1.lean at the green with ONE line changed (`diff` shows one line), built as an audit
(`bash logged-build.sh bf-NNN attempts/UnescMutRk.lean`, P2). The author's expectation, written before the run:

| red | the line | expected |
|---|---|---|
| R1 | u8 :121, `clear hsz;` before block 10 | **ONE error, at :122** (`exact jU (H1 htl _)`). `vrunV` stops at block 10's to-probe load on user_args (`ldR` needs t < Lu, and only hsz links D to Lu). 0 errors in any other declaration. |
| R2 | u1 :160, hb1 not derived (`skip`) | **TWO errors, at :163 and :165**, each `Unknown identifier hb1` (hok1's `exact hb1 hkz`, and hz2's `noz_succ hz1 hb1`). **This is a NAMING red** (evidence's READ-540 N1): it shows the skip path's discharge NAMES the term's `from[1] != 0` Boolean, not that safety NEEDS it. The need is stage 3's refutation of m1 (the fix without that test) on W1. |
| R3 | u1 :139, hoL not derived (`skip`) | **ONE error, at :141** (`refine ite_cases …` after block 1). `vrunV` stops at block 1's load of `*from` (`ldL` needs o < Lf, which only hnul with NoZ gives), and the rest of that step is not elaborated. |

SU5 as pinned names the steps. These are the lines they map to.

## Stage 2 (PREDICTIONS-SUDO-TRIPLE-2 SM5), pinned AFTER the green (bf-153) and BEFORE any run
Each is Brownfield/GreenUnesc2.lean at the green with ONE line changed.

| red | the line | expected |
|---|---|---|
| R4 | w1 :80, the sizing weakened to `hkU : k0 ≤ Lu` | **TWO errors.** (a) **:129**, block 1's exit into block 9: the `by omega` for t < Lu fails, because t = k0 = Lu is now allowed. That is the trailing `' '` one past user_args, W3's shape. (b) **:136**, w0's call: hzc still gives `k0 + 1 ≤ Lu`, the mutated statement's type. That one is the statement change itself, not a semantic stop. The copies' bounds still close (t ≤ o < k0 ≤ Lu). |
| R5 | w1 :86, `clear hto` (t ≤ o not carried) | **FIVE errors, all in w1**, each a nested `by omega`: **:102** (block 8's t < Lu on H8o's arrival), **:103** (the next trip's t + 1 ≤ o + 1), **:115** (block 8's t < Lu on H7's arrival), **:116** (t + 1 ≤ o + 2), and **:129** (block 9's t < Lu). So every write bound in m2 rests on t ≤ o. |

## Stage 3 (PREDICTIONS-SUDO-TRIPLE-3), pinned AFTER the green (bf-156, 322784d) and BEFORE any run
One file, attempts/RefuteUnescRed.lean, importing Brownfield.RefuteUnesc at the green. It holds five claims the instruments must
refuse, each a one-line `example … := by decide`, built as one audit at P2. The author's expectation, written before the run:
**FIVE errors, one per example and at its own line, and 0 anywhere else.**

| red | the line | what it shows | expected |
|---|---|---|---|
| R6 | :11, p2 on W1 claimed `stuckAt 0 2` | the stuck check sees a run that finishes (p2 W1 is done in T) | ONE error at :11 |
| R7 | :14, p1 on W1 claimed `stuckAt 0 3` | the location is read, not only the stuckness | ONE error at :14 |
| R8 | :17, p1 on W1 at fuel 10 claimed `stuckB` | the fuel binds: at 10 the run still has a step | ONE error at :17 |
| R9 | :20, p1 on W0 claimed `stuckB` | the witness store matters (T finishes p1 on W0 at its step 167) | ONE error at :20 |
| R10 | :23, W1's writes claimed to equal `byteF [93, 0]` | the bytes check reads the bytes | ONE error at :23 |

## Row 546 stage V1 (PREDICTIONS-SUDO-VALUE-1 UV6), pinned AFTER the green (bf-159) and BEFORE any run
Each is Brownfield/GreenUnescV1.lean at the green with ONE line changed, written by tools/mk_unesc_v1_reds.py (which refuses a line
whose old text differs). Each is built as one audit at P2.

| red | the line | expected |
|---|---|---|
| R11 | :28, unesc's third equation made `b :: unesc (c :: r)` (every backslash kept) | **ONE error, at :38** (unesc_esc's `by`: the goal `92 :: unesc (c :: r) = c :: unesc r` is left unsolved). 0 elsewhere: the trips use unesc_esc as stated, so the red lands in the spec lemma, not at block 7's trip (UV6(a)'s wording). |
| R12 | :162, block 10's put lemma taken at t := P.length by `rfl` (hP not used) | **ONE error, at :163** (`exact jU H rfl rfl`): the store is at ua + t, and only hP makes that the put's next cell ua + P.length. |

## Row 546 stage V2 (PREDICTIONS-SUDO-VALUE-2 UW6), pinned AFTER the green (bf-163) and BEFORE any run
Written by tools/mk_unesc_v2_reds.py (refuses a line whose old text differs); each built as one audit at P2.

| red | the lines | expected |
|---|---|---|
| R13 | :22, hOf's success arm made `put ua A fu` (the value without its trailing NUL; one line, the spec) | **ONE error, at :106** (the claim's U < D arm: `refine jU (u0V vT (put ua (allU ++ [0]) fu) …)` no longer meets the post). Not inside block 13, as UW6(a) worded it: a spec mutant reds where the spec meets the proof, and u13T states its own value. The D ≤ U arm is untouched. |
| R14 | :20, :22 and :104, the split moved to U ≤ D in vOf, hOf AND the proof's `by_cases` (three lines, so the proof is the natural one for the mutated claim) | **ONE error, at :115**: the second `by omega` (t < D for block 11's success arm) fails at t = U = D. Every other step still closes: H9V is still vacuous (U > D contradicts U ≤ D), and the NULL arm's H11V is vacuous (U > D with t = U ≤ D). |

## Row 548 D6 safety (PREDICTIONS-SUDO-D6-SAFE SD5), pinned AFTER the green (bf-167) and BEFORE any run
Written by tools/mk_unesc_d6_reds.py (refuses a line whose old text differs); each is Brownfield/GreenUnescD6.lean at the green
with ONE line changed, built as one audit at P2. **The names R6–R8 are SD5's as pinned at 11aa951; they are NOT stage 3's R6–R8
above** (a name clash in this register, the 122nd head's, disclosed in RESULTS).

| red | the line | expected |
|---|---|---|
| R6 | d10 :132, `clear hsz;` before block 12 (the copy) | **ONE error, at :133** (`exact jD (H3 htl _)`). `vrunV` stops at block 12's first user_args access: t < D comes from the room check, and only hsz links D to Lu. 0 errors in any other declaration (d10's callers take it as stated). |
| R7 | d17 :101, `clear h1;` before the `by_cases` (block 17 without 1 ≤ t) | **ONE error, at :105**, the t ≠ 1 arm's `exact jD (d18 …)`. With 1 ≤ t gone, t ≤ 0 is allowed there. `vrunV` stops at that arm's first access needing t ≥ 2: to's movechk probe at t − 2, which comes BEFORE the store at t − 1 (SD5 named the store). The t = 1 arm (:103) still closes: its store at 0 needs only 1 ≤ D ≤ Lu. |
| R8 | d3 :153, `have hoL : o < Lf := by omega` replaced by `clear hzL` | **ONE error, at :155** (`refine ite_cases …` after block 3). `vrunV` stops at block 3's load of `*from`: ldL needs o < Lf, and with z < Lf gone nothing bounds o by Lf. The rest of that step is not elaborated, so hoL's later uses by name are never reached. A `skip` in place of the `have` (stage 1's R3 form) is expected NOT to be semantic here (read, not run): o ≤ z and z < Lf are both in scope, so the stepper's own omega would derive o < Lf, and the only errors would name hoL. |

## Row 548 D6 value DV1 (PREDICTIONS-SUDO-D6-VALUE-1 DW5), pinned AFTER the green (bf-171) and BEFORE any run
Written by tools/mk_unesc_d6v1_reds.py (refuses a line whose old text differs); each is Brownfield/GreenUnescD6V1.lean at the green
with ONE line changed, built as one audit at P2.

| red | the line | expected |
|---|---|---|
| A | d3V :83, H10o's hypothesis without `++ R` (R dropped from the copy's next-trip invariant) | **FOUR errors, at :87, :117, :143 and :150**, each a place that hands H10o, or receives from it, the R-carrying form. :87 is the next trip's invariant inside H10o (`exact h` lacks R). :117 is H10s: `← List.cons_append` finds no `++` to fold. :143 is the `from[1] = 0` case's `exact hall` (hall carries R). :150 is the kept byte's `exact hall`. The escape path (H9, :109/:113) does not pass through H10o and stays green. |
| B | d3V :138, the `from[1] = 0` case closed by `exact absurd h (by omega)` (NoZr unused) | **ONE error, at :138**: omega cannot exclude o + 1 < z without NoZr, which says no zero in [s, z). |

## Row 548 D6 value DV2 (PREDICTIONS-SUDO-D6-VALUE-2 DX5), pinned AFTER the green (bf-174) and BEFORE any run
Written by tools/mk_unesc_d6v2_reds.py (refuses a line whose old text differs); each is Brownfield/GreenUnescD6V2.lean at the green
with ONE line changed, built as one audit at P2. Both are SPEC mutants (one line of a definition), so each reds where the spec
meets the proof, and every proof step that names the old syntax reds too (a seat card).

| red | the line | expected |
|---|---|---|
| A | hOfP :34, the success arm made `put ua S fu` (S kept whole: the trailing space NOT overwritten by NUL, put_last's fact gone) | **ONE error, at :145**, d1V's zero case `exact jD (d17V …)`: block 17's store gives `put ua (P.dropLast ++ [0]) fu`, and the mutated post asks for `put ua P fu`. 0 errors elsewhere: nullV uses only the NULL arm, and d17V states its own value. |
| B | vOfP :32, the result's split moved to `S.length < D` (hOfP unchanged) | **TWO errors.** (1) **:145**, the same `exact jD (d17V …)`: at \|S\| = D the term returns user_args, and the mutated claim says NULL there (`if_pos hle` at :143 no longer rewrites vOfP, so the goal keeps the `if`). This one is SEMANTIC: the zero case has only \|S\| ≤ D. (2) **:86**, nullV's `exact hn _`: `if_neg hlt` at :85 names `≤`, so vOfP's `if` stays. This one is a NAMING red: the NULL arm is still true under the mutant (D < \|S\| gives ¬ \|S\| < D). |

## Row 548 D6 reds (PREDICTIONS-SUDO-D6-REDS DR6), pinned AFTER the green (bf-177) and BEFORE any run
Written by tools/mk_refute_d6_reds.py (refuses a line whose old text differs); each is Brownfield/RefuteUnescD6.lean at the green
with ONE line changed, built as one audit at P2.

| red | the line | expected |
|---|---|---|
| C | p1V2 :38, the stuck index moved to 3 (`stuckAt bV2.length 3`) | **ONE error, at :39** (p1V2's `decide`): the kernel run sticks at user_args[4], so `stuckLoadAt 9 3` is false. 0 elsewhere: p1_refuted_V2 takes only the `stuckB` half, which still holds. |
| D | controls :52, p2 on V2 claimed `stuckB` instead of `doneB` | **ONE error, at :55** (controls' `decide`): p2's run on V2 finishes, so the conjunction is false. 0 elsewhere: nothing uses `controls`. |

## Row 607 m2 value (PREDICTIONS-M2-VALUE-1 MV8), pinned AFTER the greens (bf-336 M2V1, bf-337 M2V2) and BEFORE any run
Written by tools/mk_unesc_m2v_reds.py (refuses a line whose old text differs); each is its source at the green with ONE line
changed (`diff` shows one line), built as one audit at P2. A and C are copies of GreenUnescM2V2 (they import the green M2V1); B is
a copy of GreenUnescM2V1.

| red | the line | expected |
|---|---|---|
| A | the claim's hU :69 weakened to `U ≤ Lu` (the boundary) | **ONE error, at :76**, the second `by omega` of `exact w9V …`: the default's t < Lu at t = U. 0 elsewhere: :74's `by omega` (w0V's U ≤ Lu, the loop's need) still closes, and the corollary's `?_` (:100) now asks for U ≤ Lu, which its omega still closes. |
| B | w8V :38, `ht : t < Lu` weakened to `t ≤ Lu` (block 8's store bound) | **ONE error, at :44** (`exact jM H1 rfl rfl`): `vrunV` (:42) stops silently where block 8's access at to needs t < Lu, and nothing else bounds t. 0 elsewhere: the callers (:72, :98) still close, since t + 1 ≤ U ≤ Lu gives t ≤ Lu. |
| C | the claim's post :71 without its trailing 0 (`put ua (allU fr ff L) fu`) | **The site is pinned, not the count or the mechanism (MV8(c); R13 gave TWO `whnf` timeouts).** Errors are expected in the claim's declaration (:67–76), most likely at :76 where w9V's `put ua (allU ++ [0]) fu` meets the mutated post, and none in w9V0/w9Vs/w9V or w0V. **FORESEEN after the green, before this run, and NOT in MV8(c) as written:** the corollary (:96–102) has its own unmutated post (:99) and applies the mutated claim at :100. So a second site is expected at :100. If it fires, MV8(c)'s "at the claim's declaration only" is FALSE as worded: the corollary was added at the same pin and its dependence on the claim's post was not foreseen. |

## Row 607 m2 value through x86 (PREDICTIONS-M2-VALUE-2 MW5), pinned AFTER the greens (bf-341 port, bf-342 TransferMvV, bf-343 X86MvV) and BEFORE any run
Written by tools/mk_m2_value2_reds.py (refuses a line whose old text differs); each is its source at the green with ONE line
changed or deleted (`diff` shows one line), built as one audit at P2.

| red | the line | expected |
|---|---|---|
| P | GreenUnescM2CvV2 (generated) :66, the cap-var claim's hU weakened to `U ≤ Lu` | **ONE error, at :73**, the second `by omega` of `exact w9V …` (the default's t < Lu), as L2's red A at :76. 0 elsewhere: :71's omega (U ≤ Lu) and the corollary still close. |
| X | X86MvV :79, the value `rw` deleted (sum_copy's SX6 form) | **ONE error, at :79** (the final `exact ⟨mm, h⟩`, one line up after the deletion), an `Application type mismatch` on `h`: G alone gives `valOf w`, and the statement asks for `valOf vT`. 0 errors in mv_noFaultPV. The mutant's `STMT-ID` still reads IDENTICAL (allowance 1), since its statement is intact. |
