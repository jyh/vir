# RESULTS — STATUS-vir row 746, strlcpy's stages 0a–0d: the HARDENED term, its SAFETY and its VALUE (pinned 2736bc4)

Scored by the 178th vir head on local branch `brownfield-layer`. The order: the pin with its derivation tool (2736bc4); the objects
(T's print, then tools/mk_strlcpy_cvj.py), bf-612's log, ADDENDUM 1 and the red (d6c4076); bf-613 (the red).

**OpenBSD's strlcpy, translated with unwritten reads FAULTING, is memory-safe and has its value at L2.** `SVJ.strlcpy_cvj_safe` and
`SVJ.strlcpy_cvj_value` are the plain `strlcpy_cv_safe` and `strlcpy_cv_value` plus ONE premise, `hbyte`: every cell of src's
region holds a byte. The term's 4 poison statements sit two to a block (blocks 3 and 12), one in each arm of src's movechk test
`o + 1 = 0`; `vrunVJ` decides that test from `0 ≤ o` exactly as `vrunV` did, so each reading lemma meets one statement and steps
it with no hand step. The new proof text is 4 one-line byte facts at `s + o` (one per reading lemma) and `hbyte` passed at 12
calls. As in the c-ares writers and the sudo trio, every read's bound was already in context where the stepper met it.

| id | measured | verdict |
|---|---|---|
| HL1 | TL_strlcpy_mcvj byte-equal to the scratch print (`cmp` 0): 4 statements, 12 loads, 5 stores, 0 `FAULT`. | **HOLDS** |
| HL2 | bf-612: `wf_svj`, `fn_svj`, `ok2_svj`, `wf_svj_short` GREEN at the first build, each on [propext]. | **HOLDS** |
| HL3 | bf-612: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`; `strlcpy_cvj_safe`'s statement differs from the plain claim's by exactly the name, the `hbyte` binder and the term (`eSv'` → `eSvj'`) (scratch stmt_diff.py, by tokens; control: the safety claim against the value claim reads many hunks); `s2`, `strlcpy_of_b8`, `y12`, `y8` and the claim on [propext, Classical.choice, Quot.sound], `eSvj'_eq` on [propext]. | **HOLDS** |
| HL4 | bf-612: GreenStrlcpyCvJV1 built (2.9 s); `s2V`, `strlcpy_v1` on [propext, Classical.choice, Quot.sound]. | **HOLDS** |
| HL5 | bf-612: GreenStrlcpyCvJV2 built (1.9 s); `strlcpy_cvj_value`'s statement differs from the plain value claim's by exactly the name, the `hbyte` binder and the term (the same check); `y12V`, `y8V` and the claim on the three axioms. bf-612 (target `Brownfield.GreenStrlcpyCvJV2`) was the first build of all six files. | **HOLDS** |
| HL6 | bf-612 has no error anywhere; each hardened file has the plain's `ite_cases` count (1 → 1, in all four) and 0 `letIteT`: no tactic step was added for src's movechk test or for a statement. | **HOLDS** |
| HL7 | bf-613 (audit, s2's `hbo` deleted): `saltbuild EXIT=1`, **ONE error, at :77:25** (`Application type mismatch`), as ADDENDUM 1 placed it; `s2` and `strlcpy_of_b8` then read `sorryAx`. | **HOLDS** |
| HL8 | 2 logs (bf-612, bf-613) against the bound 4. `git diff --name-only --diff-filter=MDR 2736bc4^..HEAD -- '*.lean' brownfield/tools/` lists 0. | **HOLDS** |

**8 of 8 HOLD.**

## What it says, and what it does not
- At L2 the dead arm of each two-arm block (src's `o + 1 = 0` true) is never walked: the stepper decides it from `0 ≤ o`. Stage 3
  (`vrunRSN`, the in-range walk, no such context) is where both arms are met; its declarations over blocks 3 and 12 are measured
  before that pin (the sudo rows' y12R, y9R needed 214,199 and 203,091 heartbeats).
- strlcpy's stages 1–4a (typed, statics, env, transfer; in range over SrcSv; x86 over InstSv/X86Sv) and its witness are not done.
  2 logs so far against the row's 8–13 (re-measured) and the price's 6–10.
