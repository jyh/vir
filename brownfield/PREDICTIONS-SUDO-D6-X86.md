# PREDICTIONS — STATUS-vir row 586, stage 4: D6 through the x86 edge (InstUv, X86Uv)

Pinned 2026-12-02 by the 131st vir head on local branch `brownfield-layer`, BEFORE InstUv and X86Uv exist. It is CONDITIONAL on
stages 0b–3 going green (all queued unbuilt at this pin: bf-272..278). A red there means a dated addendum here before any stage 4
build. This is row 585 stage 4 (RESULTS-STRLCPY-X86) re-aimed. The one new shape is D6's POINTER result: `prod tbool tint`, two
words through `VRel.pair`. crc32 and strlcpy returned one `bits 64` word.

## The object
- **`Brownfield/S2B/InstUv.lean`** (`Brownfield.S2BI`): `unesc_cv_compiled`, InstSv's proof with D6's names:
  - stage 2's `uv_compile_noovf`, whose `hsrc` is discharged by stage 3's `uv_srcInRange_typed` (Lf ≤ 2⁶⁰ from `Placed`);
  - the value rewritten by stage 2's `uv_value_typed`;
  - its hypotheses are unesc_packed_cv_value's (hsz, hk, hne, hseg), plus inRange size and k, plus the frame and loader facts.
- **`Brownfield/S2B/X86Uv.lean`** (`Brownfield.S2BX`). It holds three things:
  - `args_of_seg`: Seg fr Lf ff o zs → Args fr Lf ff o zs.length, by structural recursion. It is the one new helper. It bridges
    the VALUE's hypotheses to the SAFETY triple's (k ≠ 0 from hne, Args from hseg), so unesc_x86 takes the value's set only;
  - `uv_noFaultP` from `UV.unesc_packed_cv_safe` through `s1_nostick`, as `sv_noFaultP`;
  - **`unesc_x86`**, X86Sv's composition (s2_init, S3.B.lift3u, S3.B.word_no_fault) with the x86-layout hypotheses as parameters.

## Predictions
| id | prediction |
|---|---|
| UX1 | `unesc_cv_compiled` is GREEN on the three axioms. It adds no lemma about D6's run: one application each of `uv_compile_noovf`, `uv_srcInRange_typed` and `uv_value_typed`. |
| UX2 | `args_of_seg` and `uv_noFaultP` are GREEN on the three axioms. `args_of_seg` closes by its two equations (anonymous constructors), and `uv_noFaultP` is sv_noFaultP's proof text after names. |
| UX3 | **`unesc_x86` is PROVED** on the three axioms with **no new S3 or chain lemma**. Every terminating source run is matched by an x86 state R3-related to a `.done ws` word state with `VRel … uvTr (valOf (vOfP (joinS fr ff 0 zs) D)) ws`: user_args itself (`pair (bool true) (int 0)`) when the joined output fits D, else NULL, as two words. Or it takes S3's resource exit. **No pair-specific premise appears anywhere in stage 4.** |
| UX4 | **Budget:** InstUv ≤ 50 lines, X86Uv ≤ 110. ≤ 2 builds to green at P2 on committed sources (≤ 3 counting the pinned red). 0 edits to existing files. |
| UX5 | **A pinned red** (attempts/, audit mode, one line): X86Uv with `h0`'s `envRel_cap2 hfR huR` changed to `envRel_cap2 huR hfR` (the regions swapped against Γ₀'s order [from, user_args]). **TWO errors**, by RESULTS-STRLCPY-X86 SX5's measured rule (a failed untyped `have` aborts the tactic block): the application mismatch at that argument, and "unsolved goals" at unesc_x86's `:= by`. There are 0 errors in InstUv and in uv_noFaultP. |

## What would show this file wrong
- a premise that is specific to the pair result (a VRel or S3 fact that needs more than `uvTr`);
- a new S3 or chain lemma;
- any axiom beyond the three;
- an Args/Seg bridge that needs NoZr or anything beyond Seg's own conjuncts;
- this file edited after X86Uv exists, except a dated addendum for an earlier stage's red.
