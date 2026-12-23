# RESULTS — STATUS-vir row 748, adler32_z's stages 1+2 and 3: the HARDENED typed term, statics, env, transfer, in range (pinned c937ab2)

Scored by the 179th vir head on local branch `brownfield-layer`. The order: tools/hb_dry_concat.py's order check (its own commit),
the measurement bf-626 and the pin with its tool (c937ab2); the objects by tools/mk_adler_cvj_s123.py, bf-627's log, ADDENDUM 1
and the two reds (bf27ef8); bf-628 (red A) and bf-629 (red B).

**adler32_z's hardened typed instance meets S2B's typing, statics and env premises, transfers its value, and evaluates in-range
atoms at every configuration of its run.** Stages 1–2 are the plain files under renames, `avj_value_typed` gaining exactly
`hbyte`, and EnvAvj importing EnvAv's generic `envRel_cap1`. Stage 3 (SrcAvj, 47 declarations) is SrcAv's own template at
the hardened cuts: `vrunRSNJ` walks both arms of every poison statement (in range needs no byte fact; `adler_cvj_srcInRange`'s
statement is the plain's under the renames), and each DO16 part's hand walk is `iterate 38` for the plain's 22, the count the
model derived (a poison statement costs 4 in-range steps) and both bf-626 and bf-627 accepted, and red B shows exact. The price
is again heartbeats: the eight DO16 parts rose from 76–110k to 227–303k and each carries a disclosed 400000.

| id | measured | verdict |
|---|---|---|
| HB1 | The six files are the budgeted dry run byte for byte (`cmp`, six files). | **HOLDS** |
| HB2 | bf-627: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`; the six modules built; every `#print axioms` line of the six within the three; the 27 warnings naming them are the plain's own 27 lints (bf-296). | **HOLDS** |
| HB3 | bf-627: `avj_typedB`, `avj_wfB`, `avj_fnOk`, `lift_tyAj`, `ctlAj_untyped`, `ctlAj_pair`, `ctlAj_nostore`, `ownAj_untracked` built (their statements carry the plain's `false`/`true`), each on [propext]. | **HOLDS** |
| HB4 | bf-627: `avj_ok2`, `ctlAj_ok2_big`, `avj_hT`, `avj_good`, `avj_hlen`, `avj_link`, `avj_lowerT_link`, `avj_frag_typed`, `avj_frag_eAvj'` on [propext]; `avj_compile_noovf` (EnvAv's `envRel_cap1`) and `avj_value_typed` on the three; `avj_value_typed` = `av_value_typed` with EXACTLY the `hbyte` binder added (scratch stmt_diff2.py, by tokens, the plain renamed by the generator's own WHOLE/RULES). | **HOLDS** |
| HB5 | `adler_cvj_srcInRange` (47 tokens) and `avj_srcInRange_typed` (57) EQUAL to the plain statements under the renames (the same check; control: the two hardened statements against each other DIFFER); SrcAvj holds exactly eight `set_option maxHeartbeats 400000`, on z18, z18p1–p3, z24, z24p1–p3; bf-627 has no error. | **HOLDS** |
| HB6 | bf-628 (audit, red A): `saltbuild EXIT=1`, **ONE error, at :44:55** (`Application type mismatch`, the argument `len` in `hbyte`'s slot), as ADDENDUM 1 placed it; `avj_value_typed` then reads `sorryAx`. | **HOLDS** |
| HB7 | bf-629 (audit, red B, z18p1's `iterate 37`): `saltbuild EXIT=1`, **ONE error, at :318:2** (`Type mismatch`, z18p1's bridge `exact h`), on the line ADDENDUM 1 pinned, at one of its two named columns; `z18`, `z18L`, `z16L`, `adler_cvj_srcInRange` read `sorryAx`, while `z24`, `z24p3`, `z18p3`, `z30` do not. | **HOLDS** |
| HB8 | 4 logs (bf-626 … bf-629) against the bound 5. `git diff --name-only --diff-filter=MDR c937ab2^..HEAD -- '*.lean' brownfield/tools/` lists 0 (control: `--diff-filter=A` lists the 10 new files). | **HOLDS** |

**8 of 8 HOLD.**

## What it says, and what it does not
- The DESIGN's stepper risk did not occur: SrcAv walks with `vrunRSN` (which already splits a guard and had a hardened twin), and
  its `vrunRSA` was never used. What stage 3 owed was a COUNT: the hand `iterate` of the six DO16 parts, now derived from a step
  model and shown exact by red B (37 leaves the bridge one binding short).
- Red sites so far: a dropped argument errs at the argument taking its slot (row 746's rule, held); a short hand walk errs at the
  bridge's `exact` (col 2, not the `h`).
- adler's stage 4a (X86Avj: `adler_x86j` through G) and its witness are not done. 7 logs so far (bf-623 … bf-629) against the
  row's 10–21.
