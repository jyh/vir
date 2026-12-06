# RESULTS — STATUS-vir row 750, crc32_z's stage 4a: the HARDENED crc32 through the S2B instance and the x86 edge (pinned 9de4e9f)

Scored by the 180th vir head on local branch `brownfield-layer`. The order: the pin with tools/mk_crc32_cvj_s4.py (9de4e9f); the
objects, bf-644's log and the two reds (f870010); bf-645 (red A) and bf-646 (red B), both in the foreground.

**zlib's crc32_z, translated with a read of a non-byte buf cell faulting, reaches x86 with its value:** `S2BX.crc32_x86j` is
`crc32_x86` plus ONE premise, `hbyte`, through the hardened instance `S2BI.crc32_cvj_compiled` and `S2BX.cvj_noFaultP`, each the
plain plus the same premise, on the three axioms.

| id | measured | verdict |
|---|---|---|
| HG1 | InstCvj and X86Cvj are the dry run byte for byte (`cmp`, two files). | **HOLDS** |
| HG2 | bf-644: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`, 0 warnings naming the two files (InstCvj 0.9 s, X86Cvj 1.1 s); `crc32_cvj_compiled`, `cvj_noFaultP`, `crc32_x86j` on [propext, Classical.choice, Quot.sound]. | **HOLDS** |
| HG3 | By tokens (scratch stmt_diff.py, statement spans by stmt_end.py's rule, the plain renamed by mk_crc32_cvj_s123.py's own rules plus the s4 generator's `crc32_x86` → `crc32_x86j`): `crc32_cvj_compiled` (313 → 351), `cvj_noFaultP` (122 → 160), `crc32_x86j` (643 → 681) each = the plain with EXACTLY the `hbyte` binder inserted (insert-only, 38 tokens); control `cv_noFaultP` against `crc32_cvj_compiled` DIFFERS. | **HOLDS** |
| HG4 | bf-645 (audit, red A, inside `obtain`): `saltbuild EXIT=1`, **ONE error, at :25:69** (`Application type mismatch`, `hlen` in `hbyte`'s slot), as pinned; `cvj_noFaultP` and `crc32_x86j` read `sorryAx`. | **HOLDS** |
| HG5 | bf-646 (audit, red B, inside `rw`): `saltbuild EXIT=1`, **TWO errors, at :35:44** (`Application type mismatch`) **and :30:102** (`unsolved goals`, the proof's `by`), as pinned; `crc32_cvj_compiled` reads `sorryAx`. | **HOLDS** |
| HG6 | 3 logs (bf-644 … bf-646) against the bound 4. `git diff --name-only --diff-filter=MDR 9de4e9f^..HEAD -- '*.lean' brownfield/tools/` lists 0 (control: `--diff-filter=A` lists 5: the tool, the two objects, the two red files). | **HOLDS** |

**6 of 6 HOLD.**

## What it says, and what it does not
- AJ-2's rule, measured once there (and FALSE as worded in that pin's red), now held as a PREDICTION on its second instance: a
  dropped argument inside a `rw [(…).1] at h` term costs TWO errors (the argument; `unsolved goals` at the enclosing `by`), and
  inside `obtain` ONE. Both sites were computed before the build, on the dry files, by a script whose controls reproduce AJ-2's
  measured sites.
- bf-644 ended (an idle queue) before a job registry call could be made: no row was written (none was attempted with an empty
  pid); the reds then ran in the foreground (a seat card).
- crc32's witness (a hardened twin of X86WitCr: a closed instance by probe first) and the hardened headline list are not done.
  11 logs so far (bf-636 … bf-646) against the row's 12–16.
