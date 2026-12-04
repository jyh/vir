# STATUS-vir row 709 step 6 S6b, SK5: the two reds, pinned AFTER the green (bf-389) and BEFORE either is built

Written 2026-12-04 by the 166th vir head. Each file is GreenCaresCountV.lean at the green with ONE line replaced by `sed`, each
anchor checked to occur exactly once first (line numbers kept, 269 lines each; `diff` prints one changed line each).

| red | file | the one-line diff | predicted |
|---|---|---|---|
| R1, the bound | attempts/CaresCountRedBound.lean | :168, block 5's fit `exact add1_32 (by omega)` becomes `exact add1_32 (by clear hC31; omega)` (the premise removed AT the site) | `saltbuild EXIT=1`, **EXACTLY ONE error, at line 168**. |
| R2, the spec | attempts/CaresCountRedSpec.lean | :74, cntK's tail test `byt name fn (z − 1) ≠ 46` becomes `= 46` | `saltbuild EXIT=1`, **EXACTLY FOUR errors:** one in the not-'.' branch's `he` (lines 238–239), one at k9's fit (:241, its omega), one in the '.' branch's `he` (lines 243–244), and one at the control (:257, `decide`: the mutated count of `\.` is 3, not LqC = 2). The empty-name branch (:247–248) and the witness instance do not red. |

Errors counted in both orders, beside the EXIT line.
