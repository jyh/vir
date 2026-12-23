# STATUS-vir row 709 step 6 S6d, SR4: the red, pinned AFTER the green (bf-396) and BEFORE it is built
Written 2026-12-04 by the 167th vir head. The file is GreenCaresRel.lean at the green with ONE line changed by a line-anchored
`sed`, its anchor checked to occur exactly once first (230 lines; `diff` prints one changed line).

| red | file | the one-line diff | predicted |
|---|---|---|---|
| R1, the off-the-bug premise | attempts/CaresRelRedPremise.lean | :143, `clear hb;` before rel_main's `hx` (the no-separator branch, where the premise rules out a last label ending on an escaped '.') | `saltbuild EXIT=1`, **EXACTLY ONE error, at line 143** (`hb` no longer in scope where `hx` uses it). |

Built as `PRIO=P2 ./logged-build.sh bf-397 attempts/CaresRelRedPremise.lean` (audit mode: the file's own imports, so it does not
meet the green module's declarations). Errors are counted in both orders, beside the EXIT line. The premise's SEMANTIC need is
SR2's closed control in the green file (on `\.` the writer needs 3 bytes against a count of 2), so this red shows only that the
premise is used where the design places it.
