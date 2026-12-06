# RESULTS-UNESC-W-S1B — STATUS-vir row 823 S1b: the W spec agrees with the native binary on every row inside the contract — 4 of 4 HOLD

Scored 2026-12-06 by the 196th vir head on local branch `brownfield-layer`, against PREDICTIONS-UNESC-W-S1B as pinned at d5e91f99
(before either build). **The helm's condition (@130,049,419), stated with the result: under `--in-tag` the caller's pointer array
holds TAGS (0 NULL, j the caller's string s_j), not addresses, at x86 too, so the program is not byte-for-byte sudo's caller.**

## The result
`Brownfield/UnescWSpec.lean`'s `joinW` (D6's `unesc` per argument, one argument per TAG, each followed by a space) gives, as
`(joinW …).dropLast ++ [0]`, EXACTLY the heap bytes the native ASan binary of the 1.9.5p2 W twin returned on each of the 9 rows of
row 818's table inside the contract (rows 1, 2, 3, 5, 6, 7, 8, 9, 10: argument order, a repeated string, an empty string, a
backslash before a byte, before a space, doubled, and trailing), and on each `|joinW …| ≤ sizeW …`: S fits the heap the sizing loop
asks. Kernel-decided; every expected byte comes from the native table. The 4 p2 rows outside the contract (no argument; a string or
AV with no terminator; tag 3) are excluded by name. S1 (skeleton and spec) is complete; S2 (the copy loop) is next.

## Scoring
| id | verdict | evidence |
|---|---|---|
| US1B-1 | HOLD | A fresh regeneration at scoring `cmp`s 0 for both generated files, as at the pin. |
| US1B-2 | HOLD | bf-889 (`Brownfield.UnescWSpecCheck`): `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`; UnescWSpec built in 4.2 s, the 18 checks in 1.1 s (the log's lines). |
| US1B-3 | HOLD | bf-890 (audit, file_sha256 af16436cfbf86614 = the committed red's): `saltbuild EXIT=1`; exactly 1 error (A 1, B 0) at 11:187, `Tactic \`decide\` proved that the proposition`; 0 `Stack overflow`. |
| US1B-4 | HOLD | 2 logs (bf-889, bf-890). `git diff --name-only --diff-filter=MDR d5e91f99^..HEAD` lists 0 files at this commit's parent. Neither log carries a home-directory path. |
