# RESULTS — STATUS-vir row 607: m2's VALUE at L2 against PREDICTIONS-M2-VALUE-1 (a0ca45f)

Scored 2026-12-02 by the 137th vir head on local branch `brownfield-layer`. The writer is also the builder. The order of commits:
1. the pin (a0ca45f);
2. M2V1's first cut (a2cb9ae), then bf-336 GREEN at its first build;
3. M2V2's first cut (95d95c7), then bf-337 GREEN at its first build;
4. the three reds pinned to their lines (aaf17d9), then bf-338, bf-339 and bf-340.

## The result
**`Brownfield.SM.unesc_m2_value` is GREEN** (bf-337: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`), on
`[propext, Classical.choice, Quot.sound]`. Its hypotheses are from's least zero L (0 ≤ L < Lf, a zero at L, no zero before it)
and **U + 1 ≤ Lu**, where U = |unesc of from's bytes before L|. Under them, m2's term (row 543's, unchanged) satisfies a triple from
`RegionAt fr Lf ff ∗ RegionAt ua Lu fu` whose post says three things:
- every run that returns, returns `pair (bool true) 0` (user_args itself);
- from is unchanged;
- user_args holds `put ua (unesc bs ++ [0]) fu`: the unescape, then a NUL, then fu beyond.

There is no hypothesis on size, and no NULL case.
**This is the EXACT boundary T's interpreter found** (logs/m2-value-check.out): it covers the 25,516 runs inside the caller's sizing
and the 261 outside it that finish. **The caller's sizing is the corollary** `unesc_m2_value_hzc` (L + 1 ≤ Lu, same post, same
axioms). So m2 is now proved at L2 to compute sudo's unescape whenever the unescaped string and its NUL fit, which is strictly
more than the caller's contract.

## Scores
| id | measured | verdict |
|---|---|---|
| MV1 | w1V closes with ONE premise (H9mV, the default at o = L), by strong induction on (L − o).toNat. The claim closes on L's four facts and `hU : U + 1 ≤ Lu`, with no hypothesis on size and no NULL case. w8V, w1V, w9V, the claim and the corollary are each on the three axioms (bf-336 :972-973, bf-337 :983-985). | **HOLDS** |
| MV2 | **The loop's hypothesis is `hUL : U ≤ Lu`, with no `+ 1`** (w1V, w0V). w8V takes `t < Lu` from its callers, which derive it by `congrArg List.length` from the pending-byte equation (M2V1 :72, :98). **Only the claim's `by omega` at M2V2 :76 needs `+ 1`:** the default's t < Lu at t = U. Red A confirms that this is the only place: with hU weakened to U ≤ Lu, that one omega fails, and nothing else does. | **HOLDS** |
| MV3 | **6 `ite_cases`** in M2V1 (`grep -c`), the count in GreenUnesc2's w1. **All 12 arms are named** (0 `fun _`), **and each is used.** By `grep -w`: hc at :62 and :139, hc2 at :79-80 and :133-134, hc3 at :84 and :122, hc4 at :107 and :109, hc5 at :112 and :119, hc6 at :115 and :117. Block 8 has none: `vrunV` decided its probe. The unused-variable linter is NOT cited, because bf-336 printed 0 such warnings anywhere, so it gave no positive control. | **HOLDS** |
| MV4 | **0 library lines:** `git diff --stat 409138e HEAD` over GreenUnesc1, GreenUnesc2, GreenUnescV1, GreenUnescV2, Stepper, StepperV and TL_unesc_m2_mc is empty. The term's sha256 is a9febbc7e3a495bf…, as at the pin. **New in M2V1:** TVm, H9mV, w7V, w8V, w1V, and **0 helper lemmas**. **New in M2V2:** w9V0, w9Vs, w9V, w0V, the claim, the corollary, and the **two length lemmas** unesc_len and bsN_len. | **HOLDS** |
| MV5 | w8V closes by `rw [put_snoc ua P fu (byt fr ff o) hP] at H1; exact jM H1 rfl rfl` (M2V1 :43-44): the term's stored byte is `byt` up to `rfl`, as in V1's block 10. No conversion lemma. | **HOLDS** |
| MV6 | **The planned cut held.** w9V0 and w9Vs are each green at the default limits; there are 0 `set_option` lines in either file. The tail cut was not needed. The ' ' then NUL at one cell closed inline by u13T's closure (`convert h2 using 1`, `funext`, `Function.update_apply`, `split_ifs`, `omega`), with no update lemma. M2V2 built in 1.5 s, M2V1 in 5.9 s. **Not measured:** whether ONE declaration would also have held; safety's w9 did at L2. | **HOLDS** (the cut's need is not measured) |
| MV7 | **M2V1 156 lines** (130–220). **M2V2 109 lines** (60–155). **1 build to green for each file** (≤ 3). With 3 reds, **5 builds in all** (≤ 9): bf-336 … bf-340, each `ticket P2` on committed sources. | **HOLDS** |
| MV8 | **(a) bf-338: ONE error, at :76:54**, the second `by omega` of `exact w9V …` (the default's t < Lu), as pinned. The corollary still closes. Its axiom line carries `sorryAx` only through the claim. **(b) bf-339: ONE error, at :44:14**, `Application type mismatch` at `exact jM H1 rfl rfl`, as pinned: `vrunV` stopped silently at block 8's access, and the callers stayed green. **(c) bf-340: TWO errors.** The pinned site holds: **:76:54** in the claim's declaration. A second error is at **:100:2**, the corollary. That one was foreseen in attempts/UNESC-REDS.md after the greens and before the run. It was NOT foreseen in MV8(c) as written, which says "the claim's declaration only". **The mechanism was neither R13's `whnf` timeout nor a displayed mismatch at the claim.** The post mismatch left w9V's implicit Lu unassigned, so the claim's `by omega` failed on a goal over `↑?m.81`. The corollary's error IS a displayed `Type mismatch` naming the two posts. | **(a) HOLDS, (b) HOLDS, (c) PART FALSE** (the site holds; "only" is false, because of the corollary) |
| MV9 | The corollary closes from the claim by the two length lemmas and omega, with no other lemma. **Its size is 26 lines** by the campaign's `wc` convention (M2V2 :78-103: the two lemmas and the corollary, 2 of them blank; 24 non-blank), against ≤ 25. The corollary alone is 9 lines (:95-103). | **PART FALSE** (size, by one line as counted with blanks) |

**9 predictions: 7 HOLD; MV8 and MV9 are PART FALSE as written.** Both misses are about the corollary, which was added at this pin.
Its one-line dependence on the claim's post (MV8(c)) and its two lemmas' lines (MV9) were under-foreseen.

## Reading
- **The bound enters at the store, from the value invariant alone, as the pin's reading said.** V1's invariant gives t + 1 ≤ U at
  block 8 by `List.length_append`. With U ≤ Lu, that is every store of the loop. The only `+ 1` in m2's value is for the trailing
  ' ' and NUL at t = U, the cells the fixed loop's second room check guards. Red A shows it from the other side: drop the `+ 1` and
  only that omega fails.
- **The transplant was clean:** M2V1 is u1V with the room check deleted and the state's r and flag gone, green at its first build.
  It is the third value loop over sudo's unescape, after V1 and D6's DV1.
- **What this does not claim:** anything about the cap-var term, the typed instance or x86. That is PREDICTIONS-M2-VALUE-2: the
  cv_port of M2V1/V2 (two entries in tools/mk_unesc_m2_cv.py's `files`, whose `--check` on GreenUnescM2Cv must still read
  IDENTICAL), mv_value_typed, and stage 4's value theorem. **Stage 4 under (V-b) owes a NoFaultP from the value triple**, since
  mv_noFaultP takes hzc and the 261 inputs lie outside it. The alternative is to state stage 4 under hzc through the corollary.
  That pin chooses.
- That T is correct: the proof is about TL_unesc_m2_mc as printed.

**What would show this file wrong:** a figure that does not re-drive from bf-336..340, the shas named and the two source files, or a
red that is not its one-line `diff` (tools/mk_unesc_m2v_reds.py).
