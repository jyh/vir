# STATUS-vir row 709 step 6 S6e, SV4: the red, pinned AFTER the green (bf-398) and BEFORE it is built
Written 2026-12-04 by the 167th vir head. The file is GreenCaresVersions.lean at the green with ONE line changed by a
line-anchored `sed`, its anchor checked to occur exactly once first (60 lines; `diff` prints one changed line).

| red | file | the one-line diff | predicted |
|---|---|---|---|
| R1, the off-the-bug premise | attempts/CaresVersionsRedOff.lean | :38, `clear hoff;` before `cares_rel`'s use (p1's room) | `saltbuild EXIT=1`, **EXACTLY ONE error, at line 38** (`hoff` no longer in scope). |

Built as `PRIO=P2 ./logged-build.sh bf-399 attempts/CaresVersionsRedOff.lean` (audit mode). Errors counted in both orders. The
premise's semantic need is step 3's refutation of p1's writer at `\.` and S6d's closed control (3 bytes against a count of 2).
