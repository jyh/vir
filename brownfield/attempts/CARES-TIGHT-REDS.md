# STATUS-vir row 709 step 6 S6c, ST4: the two reds, pinned AFTER the green (bf-392) and BEFORE either is built

Written 2026-12-04 by the 166th vir head. Each file is GreenCaresVT.lean (p2) at the green with ONE line replaced by a
line-anchored `sed`, each anchor checked to occur exactly once first (349 lines each; `diff` prints one changed line each).

| red | file | the one-line diff | predicted |
|---|---|---|---|
| R1, the copy's room | attempts/CaresTightRedCopy.lean | :49, `clear hWfL;` before c19T's htL length rewrite | `saltbuild EXIT=1`, **EXACTLY ONE error, at line 51** (its omega: t < Lq has no bound without |Wf| ≤ Lq). |
| R2, the outer room | attempts/CaresTightRedOuter.lean | :265, the v30 call's htL proved by `(by clear hOutL; omega)` | `saltbuild EXIT=1`, **EXACTLY ONE error, at line 265**. |

Errors counted in both orders, beside the EXIT line. Each removed premise is a term argument's or a `have`'s own, so no failed
declaration's statement feeds a later site (S6b's lesson).
