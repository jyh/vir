# STATUS-vir row 540, stage V2: strlcpy's NUL store, scan stop and return — predictions, pinned BEFORE any V2 proof

Written 2026-12-01 by the 119th vir head on local branch `brownfield-layer`, after V1 (RESULTS-STRLCPY-VALUE-1, 104c32b). **When
this file is committed, no V2 proof is in the tree.** The author built rows 537 and V1 and has seen their proofs.

## Stage V2's scope
A new file GreenStrlcpyV2.lean (importing GreenStrlcpyV1, which is not edited) discharges `H8V` with R = `ofInt 64 L` and h = `cpy`,
then composes `strlcpy_value`. The spec is:
- `cpy d s D L fs fd = if D = 0 then fd else Function.update (cpyAt d s fs fd n) (d + n) 0`, with n = `min (D − 1) L`;
- D is the term's own reading of dsize, `(ofInt 64 dsize).toNat` (size_t).

## Predictions
| id | prediction | falsified if | written |
|---|---|---|---|
| SW1 | `H8V` is proved with **0 lines changed** in GreenStrlcpyV1 and in every file it imports from this campaign. | any changes | after V1 |
| SW2 | **The claim** `strlcpy_value` takes exactly hds, hLs and L's four facts (0 ≤ L, L < Ls, the zero at L, `NoZ s fs L`). Its post is `PostV s d Ls Ld fs (ofInt 64 L) (cpy d s (ofInt 64 dsize).toNat L fs fd)`, on [propext, Classical.choice, Quot.sound]. Reading dsize as the term does means **no `dsize < 2^64`**. | another hypothesis, or another axiom | after V1 |
| SW3 | The proof needs only: three spec equations (the count's exit with the NUL store, the copied-zero exit, D = 0); ONE BitVec return lemma (`ofInt 64 (L + 1 − 0) − 1 = ofInt 64 L`, from `ofInt_add` and `add_sub_cancel`); and ONE Bool fact (`(!decide p) = false → p`, the scan's zero arm). No stepper rule, and no op fact beyond row 537's `subNsw64`. | a further lemma of any of these kinds, or a rule | after V1 |
| SW4 | The scan stops exactly at L. Its zero arm gets o = L from its zero byte, NoZ o and NoZ L (L least) by omega cases, and dst is carried unchanged as `g = cpy …`. | the scan needs a conjunct about dst beyond `g = cpy …` | after V1 |
| SW5 | **Three reds, each ONE line, each with ONE error at the named step and 0 elsewhere.** (Ra) `cpy` with `min D L` for `min (D − 1) L` (one line, both occurrences): the error is in the count's NUL-store equation, at its `min … = o` step (the NUL would sit one cell late). (Rb) The return claimed as `ofInt 64 (L + 1)` in y15V's ret step: the error is at that step, because the term returns L. (Rc) `clear hLn` at the start of the scan's zero arm: the error is at the step deriving o = L, because without L least the stop is not L. | another count, step or declaration | after V1 |
| SW6 | **≤ 200 lines** in GreenStrlcpyV2.lean and **≤ 6 builds** (the reds included), P2, committed sources, logs gated on 0 home-path lines. So row 540 lands within its price: ≤ 450 lines and ≤ 12 builds, with V1's 143 and 2. | more of either | after V1 |
