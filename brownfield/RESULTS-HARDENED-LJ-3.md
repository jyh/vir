# RESULTS — STATUS-vir row 746, the HARDENED strlcpy headline grounded (pinned beb757a)

Scored by the 178th vir head on local branch `brownfield-layer`. The order: the pin with its tool, the probe and bf-620's log
(beb757a); the object, the red, bf-621's log and ADDENDUM 1 (b6ce617); the hardened list regenerated at b6ce617 (c0c8562);
bf-622 (the red).

**The hardened strlcpy headline is applied at a closed input and GROUNDED; its x86 run at "a" reaches `done` with L = 1.**
`S2BXJ.strlcpy_x86j_closedStj` applies `strlcpy_x86j` with no hypothesis left (the byte premise discharged by X86WitZj's
`hbyteZ`), and `strlcpy_x86j_mainStj` keeps its `done` branch by the walk `okStj`. The hardened list is 14 GROUNDED / 0.

| id | measured | verdict |
|---|---|---|
| HS1 | X86WitSvj and attempts/X86WitSvjMutB.lean `cmp`-equal to the dry run (before any build). | **HOLDS** |
| HS2 | bf-621: `saltbuild EXIT=0`, 54 s, 0 errors in both orders, 0 `sorry`, the first build; `bytesStj_eq` (= 462,026) by `decide +kernel` on [propext]; `rStj_eq` by `rfl` at NStj = 1000; `okStj` at fuel 2000 by `decide +kernel`; `stubStj`, `okStj`, `strlcpy_x86j_closedStj`, `strlcpy_x86j_mainStj` on [propext, Classical.choice, Quot.sound]. | **HOLDS** |
| HS3 | bf-621's `#check`: `strlcpy_x86j_mainStj : ∃ mm ws m', S3.R3 CStj PStj laySc (done ws, m') (runP PStj mm cpuSt) ∧ VRel … (bits 64 (ofInt 64 1)) ws`: one `∃ mm ws m'`, one `done ws`, one `VRel`, no `∨`, no `ResWhy`. | **HOLDS** |
| HS4 | bf-622 (audit): `saltbuild EXIT=1`, **ONE error, at :32:20** (`decide` proved the proposition false: 462,026 < 2 ^ 16), as pinned; no `Stack overflow`. | **HOLDS** |
| HS5 | tools/mk_headlines_x86j.py at b6ce617: 14 rows (row 745's 13 and `strlcpy_x86j`); `harness/headline_apps.py --sha c0c8562` (main checkout) over it: **14 GROUNDED, 0 UNGROUNDED, 0 OPEN, 0 GROUNDED-UNLOGGED**; the plain list at c0c8562 **32 / 0 / 0**, unchanged. Before the object (424c64a) the same 14 rows read 13 / 1 / 0, `strlcpy_x86j` the one. | **HOLDS** |
| HS6 | 2 logs after bf-620 (bf-621, bf-622) against the bound 4: holds. The no-edit check as worded, `git diff --name-only --diff-filter=MDR beb757a^..HEAD -- '*.lean' brownfield/tools/` from the toplevel, lists **1**: tools/split_block_cv.py, MODIFIED by row 748's prep (9bc9d0d), a commit of mine interleaved after this pin's objects and before its red was scored. Over the pin's own commits (beb757a^..c0c8562) it lists 0 (control: `--diff-filter=A` lists 4). | **FALSE as worded** (the budget holds; the range end was HEAD, and my interleaved commit is in it) |

**5 of 6 HOLD; HS6 FALSE as worded (its no-edit half; the logs half holds).**

## What it says, and what it does not
- Row 746 is whole: strlcpy hardened through x86 and grounded in 11 logs (bf-612..622) against the price's 6–10 (re-measured
  8–13); every object green at its first build; every red ONE error at its placed site.
- The red waited 87 min (5,237 s by its log's stamps) in the shared build queue behind two other seats' long builds; the build itself is an audit of one file.
- Not done: a twin of `strlcpy_x86_of_gen` (the hardened list carries no `_of_gen` row, as row 745 recorded for sudo).
