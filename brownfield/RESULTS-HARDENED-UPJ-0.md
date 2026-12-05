# RESULTS — STATUS-vir row 745, p1's stages 0a + 0b: the HARDENED sudo VULNERABLE loop's term and its VALUE on the domain (pinned 532bdb6)

Scored by the 177th vir head on local branch `brownfield-layer`. The order: the pin with its derivation tool (532bdb6); the objects
(T's print, then tools/mk_unesc_p1_cvj.py), committed before any build; bf-590 (green); ADDENDUM 1 and the red; bf-591 (the red).

**sudo 1.9.5p1's vulnerable unescape loop, translated with unwritten reads FAULTING, has its value at L2 on the NoBug domain with
ONE premise more than the plain claim.** `UPJ.unesc_packed_p1_cvj_value` is `unesc_packed_p1_cv_value` (IL1) plus `hbyte`. The 7
poison statements are stepped by `vrunVJ` with no hand step; the new proof text is 4 one-line byte facts and `hbyte` at 5 calls.
p1's read of from[o + 1] after a backslash (the bug's read, unguarded by `from[1] != 0`) had its bound in context from o < z, as
the pin said.

| id | measured | verdict |
|---|---|---|
| HP1 | TL_unesc_packed_mcvj byte-equal to the scratch print (`cmp` 0): 7 statements, 21 loads, 8 stores, 0 `FAULT`. | **HOLDS** |
| HP2 | bf-590: `wf_upj`, `fn_upj`, `ok2_upj`, `wf_upj_short` GREEN at the first build, each on [propext]. | **HOLDS** |
| HP3 | bf-590: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`; the claim's statement = the plain one plus the `hbyte` binder (scratch stmt_diff.py: the name, one insert); `d3V`, `d1V` and the claim on [propext, Classical.choice, Quot.sound]; `letIteT` 0 times. | **HOLDS** |
| HP4 | bf-590 is the first build and has no error anywhere. Its two linter warnings (:79:23, :85:23, `tac1 <;> tac2`) are the plain file's text: `<;>` occurs twice in each file, the same lines shifted by the header. | **HOLDS** |
| HP5 | bf-591 (audit, d3V's `hbo1` deleted): `saltbuild EXIT=1`, **ONE error, at :191:29**, as ADDENDUM 1 placed it. | **HOLDS** |
| HP6 | 2 logs (bf-590, bf-591) against the bound 4. `git diff --name-only --diff-filter=MDR 532bdb6^..HEAD -- '*.lean' brownfield/tools/` lists 0. | **HOLDS** |

**6 of 6 HOLD.**

## What it says, and what it does not
- p1's stages 1–4a (TypedUp … X86Up; SrcUp's block 9 has the two-arm shape that cost D6's `y12R` a disclosed budget in range) and
  the version theorem over D6 and p1 are not done. 2 logs so far against p1's 5–10.
