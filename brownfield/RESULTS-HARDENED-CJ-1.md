# RESULTS — STATUS-vir row 750, crc32_z's stages 1+2 and 3: the HARDENED typed term, statics, env, transfer, in range (pinned 590c46f)

Scored by the 180th vir head on local branch `brownfield-layer`. The order: the measurement bf-640 and the pin with its tool
(590c46f); the objects by tools/mk_crc32_cvj_s123.py, bf-641's log, ADDENDUM 1 and the two reds (5e8b484); bf-642 (red A) and
bf-643 (red B).

**crc32_z's hardened typed instance meets S2B's typing, statics and env premises, transfers its value, and evaluates in-range
atoms at every configuration of its run.** Stages 1–2 are the plain files under renames: TypedCvj is TypedCv's instance section
alone (TypedCv's checker, imported, types the 9 statements and their else arms unchanged), EnvCvj imports EnvCv's generic
`envRel_cap2`, and `cvj_value_typed` gains exactly `hbyte`. Stage 3 (SrcCvj) is SrcCv's own text at the hardened cut: the
generator DERIVED the cut (59) and the walk (`iterate 68`) from the two terms, both equal to DESIGN-CRC32-HARDENED §3's, and red B
shows the walk exact. The price is again heartbeats: s4 and s4b read 313,034 and 237,843 and each carries a disclosed 400000.

| id | measured | verdict |
|---|---|---|
| HF1 | The six files are the budgeted dry run byte for byte (`cmp`, six files). | **HOLDS** |
| HF2 | bf-641: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`; the six modules built (SrcCvj 39 s, the rest ≤ 6.4 s); 25 `#print axioms` lines, every one within the three; the 4 warnings naming them are the plain SrcCv's own 4 lints (bf-299). | **HOLDS** |
| HF3 | bf-641: `lift_tyj`, `cvj_typedB`, `cvj_wfB`, `cvj_fnOk`, `ctlj_untyped`, `ctlj_tint`, `ownj_untracked` built (the controls' statements carry the plain's `false`/`false`/`true`), each on [propext]. | **HOLDS** |
| HF4 | bf-641: `cvj_ok2`, `ctlj_ok2_big` (`= false`), `cvj_hT`, `cvj_good`, `cvj_hlen`, `cvj_link`, `cvj_lowerT_link`, `cvj_frag_typed`, `cvj_frag_eCvj'` on [propext]; `cvj_compile_noovf` (EnvCv's `envRel_cap2`) and `cvj_value_typed` on the three. By tokens (scratch stmt_diff.py: statement spans by stmt_end.py's rule, the plain renamed by the generator's own rules, exec'd from its text): `cvj_value_typed` = `cv_value_typed` with EXACTLY the `hbyte` binder inserted (206 → 244 tokens, insert-only, 38 = the binder); `cvj_compile_noovf` EQUAL (226). | **HOLDS** |
| HF5 | `crc32_cvj_srcInRange` (40 tokens) and `cvj_srcInRange_typed` (55) EQUAL to the plain statements under the renames (the same check; control: `crc32_cv_srcInRange` against `cvj_srcInRange_typed` DIFFERS); SrcCvj holds exactly two `set_option maxHeartbeats 400000`, on s4b and s4; bf-641 has no error. | **HOLDS** |
| HF6 | bf-642 (audit, red A): `saltbuild EXIT=1`, **ONE error, at :43:65** (`Application type mismatch`, the argument `hlen` in `hbyte`'s slot), as ADDENDUM 1 placed it; `cvj_value_typed` then reads `sorryAx`, the three link facts do not. | **HOLDS** |
| HF7 | bf-643 (audit, red B, s4's `iterate 67`): `saltbuild EXIT=1`, **ONE error, at :127:2** (`Type mismatch`, s4's bridge `exact h`), the pinned line and column, not the named alternative; of the six printed lemmas, `s4`, `s3`, `s0`, `crc32_cvj_srcInRange` read `sorryAx`, while `s4b` and `s6` do not. | **HOLDS** |
| HF8 | 4 logs (bf-640 … bf-643) against the bound 5. `git diff --name-only --diff-filter=MDR 590c46f^..HEAD -- '*.lean' brownfield/tools/` lists 0 (control: `--diff-filter=A` lists the 10 new files). | **HOLDS** |

**8 of 8 HOLD.**

## What it says, and what it does not
- DESIGN §3's two derived numbers (walk 68, cut 59) are now the generator's derivations from the terms, not typed constants, and
  each has a check that can fail: the cut must have the plain's LIVE shape and the plain's binding count net of statements; the
  walk is shown exact by red B (67 leaves the bridge one binding short: `genOk` admits the zext, so the two erasures and the
  `vstepR` all succeed one binding early, and only the bridge sees it).
- A finding of shape, not of proof: crc32's TypedCv is the first of the typed family and carries the generic checker beside its
  instance, so a token-rename port of the whole file would have redeclared the checker; the twin holds the instance section only.
- Red sites so far, all held: a dropped argument errs at the argument taking its slot; a short hand walk errs at the bridge's
  `exact` (col 2).
- crc32's stage 4a (X86Cv, and InstCv: the term through G) and its witness are not done. 8 logs so far (bf-636 … bf-643) against
  the row's 12–16.
