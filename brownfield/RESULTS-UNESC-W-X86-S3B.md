# RESULTS-UNESC-W-X86-S3B — STATUS-vir row 827, stage S3b: the whole of W's term in range at stage 3

Scored 2026-12-06 by the 201st vir head on local branch `brownfield-layer`, against PREDICTIONS-UNESC-W-X86-S3B (pin 9eeb8ae4,
before bf-915; no addendum). **The helm's condition rides with every result (@130,049,419): under `--in-tag` the caller's
pointer array holds TAGS (0 NULL, j the caller's string s_j), not addresses, at x86 too, so the program is not byte-for-byte
sudo's caller.**

## Verdict: 8 of 8 HOLD; `uw_srcR` proved
`Brownfield.SRCUW.uw_srcR` (S2B/SrcUwL.lean): for every state, block 0's entry of sudo set_cmnd's FIXED W twin is in range
(`SrcInRange`) on every store whose region map R gives NewArgv, call, s1 and s2 lengths La, Lc, L1, L2 ≤ 2^60. Its 29 block lemmas
(S2B/SrcUw.lean) are GENERATED from T's term; the four loops are strong inductions. One declaration carries a disclosed budget:
w22R, `maxHeartbeats 400000` at its measured need (354,270, bf-914).

| id | verdict | evidence |
|---|---|---|
| S3B-1 | **HOLDS** | A fresh regeneration into scratch after the four builds: SrcUw.lean (no flag), attempts/S3bArm.lean (`--arm --profile`) and logs/mk-unesc-w-s3b.out (`--print`), `cmp` 0 each. |
| S3B-2 | **HOLDS** | bf-915 THE ARM, built before SrcUw.lean: `saltbuild EXIT=1`, exactly **3** errors (`:L:C: error` 3, `^error:` 0), one each in w3R, w19R, w22R: **390:86** and **432:86** "omega could not prove the goal" (the SIXTH premise, at its `omega` column), and **155:65** (b3: the first alternative's `by assumption` found no read bound and did NOT commit; so the second alternative ran on the jump to block 4 and its `rfl` met H5's state (`sWv 5 …` against tag 4): "Application type mismatch"). |
| S3B-2p | **HOLDS, no addendum** | 29 readings (elaboration and kernel): b22 300,763 (under its budget), b19 168,777, b13–b18 95,350–112,769, b3 101,753, b27 96,380, the rest ≤ 83,256. None but b22 over 180,000. |
| S3B-3 | **HOLDS** | bf-916 `Brownfield.S2B.SrcUw`: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`, built in 86 s. 30 axiom lines: 29 `[propext, Classical.choice, Quot.sound]`, `toNat_lt_of_disp` `[propext, Quot.sound]` (a subset). |
| S3B-4 | **HOLDS** | bf-917 `Brownfield.S2B.SrcUwL`: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`, built in 1.1 s. 6 axiom lines: `toNat_inc64u` `[propext, Quot.sound]`; `w3L`, `w1L`, `w13L`, `w11L`, `uw_srcR` the three. |
| S3B-5 | **HOLDS** | 4 logs: bf-914, bf-915, bf-916, bf-917; inside the 3–7 estimate. |
| S3B-5b | **HOLDS** | bf-916's EXIT=0: w22R inside its 400,000, no other declaration timed out at 200,000 (b19, the nearest by the arm's proxy, included). |
| S3B-6 | **HOLDS** | `git diff --name-only --diff-filter=MDR 9eeb8ae4^..HEAD`: 0 files (control: `--diff-filter=A` lists the pin's 8 added files), measured before this file's commit. |

## What the arm says
The bound S3b0 added is load-bearing at exactly the three places the plan read: the strlen counter (b3, its measure needs
d7.toNat < 2^60 from the read) and from's `+1` after a dispatch probe (b19, b22). Everywhere else the regions' premises suffice.

## Limits
- Stage 3 only: arithmetic in range, not memory safety and not the value (the value is row 823's S4; the x86 headline is S3d's
  and row 828's).
- `uw_srcR` is not yet instantiated: S3d discharges `uw_compile_noovf`'s hsrc from it at the typed instance; that instance is the
  closed witness (a seat card).
- The budget on w22R is a disclosed exception to a seat card, at a measured need, on one declaration.

## Disclosed
- bf-914's `#count_heartbeats in` sat AFTER the docstring: a parse error; the count still ran.
- A plan correction (PREDICTIONS §1): b1's and b11's tag test needed a split the plan did not name.
- One shell slip this head, no file touched: a throwaway heredoc fed to python (a seat card).
