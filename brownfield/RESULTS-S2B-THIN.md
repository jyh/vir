# RESULTS — STATUS-vir row 578: the THIN B chain (PREDICTIONS-S2B-THIN, pinned at 28381e0)

Scored by the 129th vir head on local branch `brownfield-layer`. The object was generated at de5f76d (mk_s2b_thin.py, rc 0) and
committed before its first build. Every count below is read from a log or recomputed by a named script.

| id | verdict | receipt |
|---|---|---|
| TH1 | **HOLDS** | bf-246, `saltbuild EXIT=0`, 0 errors in both orders. LEANCOUNT `constants=908 dependent=154` over the five originals (auxiliaries included). `tools/thin_census_cmp.py` (rc 0): **MISSING 0, GEN-ONLY 0, LEAN-ONLY 0, AGREE 135 of 135**. The 60 kept are exactly the Lean-dependent declarations among the 135. |
| TH2 | **HOLDS** | bf-247 (attempts/ThinProbe.lean: NoOvfSrcT + S3.Proved in ONE file), `saltbuild EXIT=0` at its FIRST build, 0 errors in both orders, 0 sorry. The five thin modules were built in it (Sim2T 9.4 s). `git log de5f76d..HEAD` on the five generated files: 0 commits. No byte was edited. |
| TH3 | **HOLDS** | THINCOUNT `constants=256 leaks=0 B-using=154 twin-dep=153 twin-dep-without-B=0 orig-dependent=154`. Every one of the 256 `THIN` lines reads `leak=0`. `PLANT probePlant leak=1`. |
| TH4 | **HOLDS** | `S2INIT B.SRel=true SRel=false HasTypeB=true HasType₂=false`, exactly as pinned. |
| TH5 | **HOLDS** | `twin-dep-without-B=0`. All 60 kept names read exactly `THIN VIRC.B.<name> twin=dep B=1 leak=0` (60 of 60, joined by script with the plan). Axioms: VIRC.B.s2_init, VIRC.B.compile_refines_noovf and the four generated `#print axioms` tops are each `[propext, Classical.choice, Quot.sound]`. |
| TH6 | **HOLDS** | bf-248 (attempts/ThinClash.lean: the FAT NoOvfSrcB beside S3.Sem3), `saltbuild EXIT=1`, ONE error: `import VIRC.Sim2 failed, environment already contains 'VIRC.WOutL.below.cons' from Brownfield.S2B.Sim2B`. The clash test can fail, and does on the fat chain. |

## TH1's controls (the comparison can fail)
Both are run on bf-246's own log with a plan altered by one line:
- **BodyOK flipped from kept to not kept:** rc 1, `LEAN-ONLY 1 (VIRC.BodyOK)`, AGREE 134 of 135.
- **SRel renamed to SRelX:** rc 1, `MISSING 1 (VIRC.SRelX)`, AGREE 134 of 135.

## The lines that are not the 60 (TH5's population, read whole)
- 153 thin constants have a dependent twin. That is one fewer than the 154 original dependents: `VIRC.EnvRel.lookup.match_1_20`
  has no twin of that name, because a match auxiliary's numeric suffix differs between modules. The suffix belongs to the
  auxiliary, not to a user declaration.
- 5 read `twin=ind`, all `_proof_` auxiliaries whose numbering differs from their twins:
  - VRel.length._proof_1_3 and _1_4;
  - s2_run._proof_1_3 and _1_4;
  - s2_converse._proof_1_1.
- 98 read `twin=none`, auxiliaries generated on demand in the thin modules: equation lemmas 43, `_sparseCasesOn` 23, splitters 10,
  `_simp_` 10, `_proof` 11, one `match_1`.
- All 256 read `leak=0`.

## Reading
- The by-name closure (statement for a theorem, text for a definition) and Lean's by-term closure (type for a theorem;
  type, value or constructor types otherwise) select the same 60. So no typing dependence hides behind elaboration in these
  five files: no notation, no instance and no unfolding reaches it.
- Of the 908 constants, 154 are dependent. The 94 beyond the 60 are ALL named under one of the 60 (94 of 94; the other
  count is 0). These are the kept declarations' constructors and auxiliaries. Checked by script, joining bf-246's `LEAN dep`
  lines with the plan.
- **Row 578 is DONE.** The thin chain and S3's whole edge closure elaborate in one environment, unedited, at the first build. The
  namespace argument (innermost first) carried for all 60 declarations: the flags F1 and F2 read 0, and no resolution error
  appeared. `VIRC.B.s2_init` concludes `VIRC.B.SRel`. SURVEY-S2B-TYPING's route (b) is open, so route (a), the 568 KB copy, is
  not needed.
