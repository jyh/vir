# RESULTS — STATUS-vir row 600 stage 0b: m2's green triple on its `--cap-var` term (PREDICTIONS-M2-CV, pinned 1038f51)

Scored by the 135th vir head on local branch `brownfield-layer`. The order:
1. the pin, with its tools (1038f51): tools/mk_unesc_m2_cv.py, tools/default_block_cv.py and cv_port.py's optional `default` key;
2. the generated GreenUnescM2Cv.lean and the red attempts/GreenUnescM2CvMutD.lean (tools/mk_m2cv_red.py), unedited, committed
   before any build (6c52ec1);
3. bf-323 green, then bf-324 the red.

**`Brownfield.MV.unesc_m2_cv_safe` is GREEN at the first build** (bf-323: `saltbuild EXIT=0`, 0 errors in both orders, no `sorry`;
GreenUnescM2Cv built in 5.7 s), on `[propext, Classical.choice, Quot.sound]`. It is row 543's `unesc_m2_safe`, word for word, with
`eUnescM2 ua size fr` read as `eMv' ua size fr := ((eMv size).subst 0 (.const (.cap fr))).subst 0 (.const (.cap ua))`: T's
`--cap-var` term closed by from's cap at Γ₀ index 0 and user_args's at index 1. `eMv'_eq` is on `[propext]`.

| id | measured | verdict |
|---|---|---|
| MC1 | `mv_chain` and `mv_default` (against the NEW `mvRet`, the cap-var default printed by default_block_cv.py) close by `rfl` in bf-323: no error anywhere in the log. | **HOLDS** |
| MC2 | Green at build 1 of ≤ 3, on the three axioms; `unesc_m2_cv_safe`'s statement is the source's after the instance rename; the block lemmas w9 w8 w7 w1 w0 carry their source tactic text (the generator's `--check` reads 1 of 1 IDENTICAL). | **HOLDS** |
| MC3 | bf-324 (attempts/GreenUnescM2CvMutD.lean: mvRet's right-hand side = GreenUnesc2's `mRet`, one line): `saltbuild EXIT=1`, **TWO errors, both at line 27, `mv_default`**: `:27:0` "Not a definitional equality: (splitN 64 tl_unesc_m2_mcv_body).2 … mvRet" and `:27:67` "Type mismatch … rfl". Counted in both orders (2 and 2). No other declaration errs: the block walks elaborate over the movechk default too. | **PART FALSE** (the count: 2, not 1; the site holds) |
| MC4 | GreenUnescM2Cv 159 lines (≤ 170); 1 build to green plus 1 red; the engine edit (cv_port.py) is in the pin commit with its control (12 of 12 IDENTICAL). From the pin to this commit, `--diff-filter=MDR` lists only RESULTS-SUMCOPY-SQUARE.md, row 598's same-day addendum, not this stage. | **HOLDS** |

## Reading
- **The red shows what the `default` key buys:** with the movechk default in place of the cap-var one, only `mv_default` fails.
  Lean reports a failed `rfl` statement as two errors at one declaration (the definitional check and the term's type), which is
  why MC3's count was 2. Without the key the port is false at exactly one theorem.
- **m2's default block is the first with memory ops in a cap-var port** (D6's, strlcpy's and adler's defaults hold none). The
  engine now carries it from the term, mechanically; every earlier port reproduces unchanged.
- **Next (stage 2):** StaticsMv, EnvMv and TransferMv, D6's StaticsUv/EnvUv/TransferUv re-aimed (one `ofInt .w64` bind; arm (S):
  no `value_typed`). Pinned before its build.
