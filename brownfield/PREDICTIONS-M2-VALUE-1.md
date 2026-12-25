# STATUS-vir row 607: m2's VALUE at L2 (M2V1 the loop, M2V2 the claim) — predictions, pinned BEFORE any m2 value Lean

Written 2026-12-02 by the 137th vir head on local branch `brownfield-layer`, after PRICE-M2-VALUE (409138e).
**When this file is committed:**
- no m2 value Lean exists (no GreenUnescM2V1/V2), and no build has run on one;
- the term is row 543's, unchanged: TL_unesc_m2_mc.lean (sha256 a9febbc7e3a495bf…, last touched 7e127f8);
- GreenUnesc1, GreenUnesc2, GreenUnescV1 and GreenUnescV2 are not edited by this stage.

This pin covers the L2 value only. The cap-var port, `mv_value_typed` and stage 4's value theorem are pinned in
PREDICTIONS-M2-VALUE-2, after this stage is scored.

## The arm: (V-b), the exact boundary (PRICE-M2-VALUE's recommendation, now checked against V1's text)
The price note left one reading unchecked: that V1's invariant bounds t by the unescaped length U. **It does.** u1V's invariant
(GreenUnescV1.lean:169-170) carries `(P.length : Int) = t` and `P ++ unesc (bsR fr ff L o) = allU fr ff L`. The length of an
append gives t ≤ U. At block 8 the byte at o is still pending (u8V's `hall`, :153: `P ++ byt fr ff o :: … = allU`), so t + 1 ≤ U
there. So the bound every store needs comes from the value invariant alone. (V-b) needs no `t ≤ o` step (safety's w1) and no
`t ≤ D` (V1's room check, which m2 deleted).
- **(V-b), taken:** U + 1 ≤ Lu, with L from's least zero. It is stronger than the caller's sizing (it covers the interpreter's 261
  finishing runs with L + 1 > Lu, logs/m2-value-check.out).
- **(V-a), the fallback:** the caller's sizing at the least zero, L + 1 ≤ Lu. It is predicted below as a COROLLARY of (V-b), not
  a separate proof. **The fallback fires** if M2V1 under (V-b) is not green within 3 builds. Then the loop invariant takes safety's
  `t ≤ o` and the claim takes L + 1 ≤ Lu, on the same files. That would be reported as a fork taken.

## The design (pinned here)
Two new files in namespace `Brownfield.SM` (GreenUnesc2's, so tools/cv_port.py can carry them as D6's V1/V2 were carried):
- `Brownfield/GreenUnescM2V1.lean` imports GreenUnesc2 and GreenUnescV1;
- `Brownfield/GreenUnescM2V2.lean` imports M2V1 and GreenUnescV2 (for `vT` only).

V1's spec is reused by import, with nothing copied: byt, isSp, unesc and its three equations, bsR/bsR_succ/bsR_end, allU, put,
put_nil, put_snoc, rd_bs/rd_sp/rd_ge9/rd_le13, isSp_t/f1/f2, dec_false, PostV. The plumbing is GreenUnesc2's: FatM, sM, goM,
goRM, jM, FatM_subst and mRet.
- **`TVm`** is the value triple from block k: GreenUnesc2's state `sM k sz sa t o ua fr`, pre `RegionAt fr Lf ff ∗ RegionAt ua Lu g`,
  post `PostV fr ua Lf Lu ff v0 hU`. m2's state has no r and no flag.
- **`w1V`, the loop at block 1**, by strong induction on (L − o).toNat. Its invariant is V1's with the room bound deleted: 0 ≤ o ≤ L,
  `P.length = t`, `P ++ unesc (bsR fr ff L o) = allU`, g = `put ua P fu`. L's four facts (0 ≤ L < Lf, a zero at L, NoZ L) and
  **`U ≤ Lu`** are fixed hypotheses. It has **ONE premise:** the default (block 9) from o = L with P = allU and t = U.
- **`w8V`** (block 8, the copy) takes `t < Lu`, which its caller derives from the pending-byte equation by length. **`w7V`** is u7V
  for m2.
- **M2V2:**
  - the default block, `w9V`;
  - the entry `w0V` (block 0, then w1V at (0, 0, []) with put_nil);
  - **the claim `unesc_m2_value`:** on L's four facts and `hU : (allU fr ff L).length + 1 ≤ Lu`, with no hypothesis on size,
    `Triple (RegionAt fr Lf ff ∗ RegionAt ua Lu fu) (eUnescM2 ua size fr) (PostV fr ua Lf Lu ff vT (put ua (allU fr ff L ++ [0]) fu))`;
  - the corollary `unesc_m2_value_hzc`, with L + 1 ≤ Lu in place of hU.
- **THE DEFAULT BLOCK'S CUT, planned here (a seat card, a seat card):** w9V is TWO declarations from
  the start, split by `t = 0` as safety's w9 splits (GreenUnesc2.lean:62):
  - `w9V0` (t = 0, no probe at t − 1);
  - `w9Vs` (t ≠ 0, with the probe);
  - w9V is a wrapper that does the `by_cases` and calls them.
  Safety's w9 held both arms in one declaration at L2. The value adds the post's pointwise closure to each arm, and the stage-3
  default crossed the budget at its tenth step. So each arm gets its own budget before anything is measured. **The response held
  in reserve** if an arm still times out: a k-step cut probe (tools/mk_srcmv_y9_probe.py's form), then the tail cut at the second
  store. No `set_option maxHeartbeats`.

## Predictions
| id | prediction | measured by | falsified if |
|---|---|---|---|
| MV1 | **`w1V` closes** on the invariant above, with ONE premise (the default at o = L), by strong induction on (L − o).toNat. **`unesc_m2_value` closes** on L's four facts and `U + 1 ≤ Lu` alone, with NO hypothesis on size and no NULL case. Both are on `[propext, Classical.choice, Quot.sound]` at most. | the bf logs' `saltbuild EXIT=` and `#print axioms` | another hypothesis or premise, or an axiom beyond the three |
| MV2 | **The bound splits as the interpreter's census says.** The loop needs only `U ≤ Lu`: t + 1 ≤ U at block 8, by length from the pending-byte equation. Only the default's two stores, ' ' then NUL at t = U, need `U + 1 ≤ Lu`. So w1V and w8V state no `+ 1`, and the claim derives the default's `t < Lu` from hU. | the source | the loop needing U + 1 ≤ Lu, or the default needing more |
| MV3 | **The case tree is u1V's minus the room check.** M2V1 has exactly **6 `ite_cases`** (blocks 1–6, the count in GreenUnesc2's w1 by `grep -c`). **All 12 arms bind and use their Boolean**, where safety's w1 used 2 and discarded 10. Block 8 has none: its movechk probe is decided by `vrunV` from 0 ≤ t < Lu. | `grep` on the source | another count, or a discarded arm |
| MV4 | **0 library lines and 0 helper lemmas in M2V1.** V1's spec is reused by import. GreenUnesc1, GreenUnesc2, GreenUnescV1, GreenUnescV2, Stepper and StepperV are unchanged (`git diff` empty). **New in M2V1:** TVm, the premise's def, w7V, w8V, w1V. **New in M2V2:** w9V0, w9Vs, w9V, w0V, the claim, the corollary, and **at most two length lemmas** for the corollary: unesc does not lengthen, and bsN k has length k. | the source; `git diff` | a library line, or a helper beyond those |
| MV5 | **w8V closes by put_snoc at x = byt fr ff o**, as V1's u8V does. The term's copy stores the loaded byte in the form block 10 of the fixed loop stores it, so `jM` closes by `rfl`. | the source | a conversion lemma for the stored value |
| MV6 | **The planned cut holds and suffices.** w9V0 and w9Vs are each green at the default limits. The tail cut is NOT needed at L2. The ' ' overwritten by the NUL at one cell closes inline, by u13T's `funext`/`Function.update_apply`/`split_ifs`/`omega` closure, with no update lemma. | the logs; the source | a timeout in either arm, or an update lemma |
| MV7 | **Size and builds.** M2V1 **130–220 lines**. M2V2 **60–155 lines**: the price's 60–130 plus ≤ 25 for the corollary, which was added at this pin. **≤ 3 builds to green for each file. 3 reds**, so **≤ 9 builds in all**, each `ticket P2` on committed sources in the existing built tree. | `wc -l`; the logs | more |
| MV8 | **Reds, each a one-line mutant, pinned to its line AFTER the green and BEFORE its run.** (a) **The boundary:** the claim's hU weakened to `U ≤ Lu` reds ONLY at the claim's derivation of the default's `t < Lu`, ONE error. The loop and w9V's arms stay green. (b) **The store bound:** w8V's `t < Lu` weakened to `t ≤ Lu` reds ONLY inside w8V, at block 8's store, with the error count measured (1 predicted). (c) **The NUL:** the claim's post without its trailing 0 (`put ua (allU fr ff L) fu`) reds at the claim's declaration only, not in M2V1 and not in w9V's arms. Only the SITE is pinned. R13 (RESULTS-SUDO-VALUE-2 UW6) gave TWO `whnf` heartbeat timeouts at the claim, not a displayed mismatch, so the count and the mechanism are measured, not predicted. | the reds' logs, counted in both orders | a red elsewhere than pinned, or green |
| MV9 | **The corollary (V-a) closes in ≤ 25 lines** from unesc_m2_value: L + 1 ≤ Lu with U ≤ L gives U + 1 ≤ Lu. U ≤ L follows from the two length lemmas of MV4. | the source | more lines, or a lemma beyond the two |

**What would show this file wrong:** a row edited after M2V1's Lean is committed. A count in it that does not re-drive from the source,
the term or logs/m2-value-check.out.

## What this pin does not cover (forward notes, not predictions)
- **Stage 4 under (V-b).** mv_noFaultP (X86Mv.lean) takes the caller's sizing hzc. The 261 inputs of (V-b) that hzc does not cover
  need NoFaultP from the VALUE triple's safety half instead. So stage 4's value theorem owes a second NoFaultP over the cap-var value
  triple (mv_noFaultP's text after names, about 25 lines), or it is stated under hzc through the corollary. PREDICTIONS-M2-VALUE-2
  chooses; the price's stage-4 row (60–90 lines) holds either way.
- **The port.** M2V1 and M2V2 sit in Brownfield.SM so tools/mk_unesc_m2_cv.py can carry them by adding two entries to its `files`
  list. Its `--check` on GreenUnescM2Cv must still read IDENTICAL after that edit.
