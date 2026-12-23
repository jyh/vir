# PREDICTIONS — STATUS-vir row 578: the THIN B chain (typing-dependent declarations only, in namespace VIRC.B)

Pinned 2026-12-02 by the 129th vir head on local branch `brownfield-layer` at 1b29090, BEFORE the generator wrote any Lean file
and BEFORE any build for this row. Stages 1–4 are green on the FAT chain (RESULTS-S2B-INST). The design is SURVEY-S2B-TYPING's
Addendum, route (b).

## Why a thin chain
The fat chain (Sim2B, S2B, NoOvfB, ComposeB, NoOvfSrcB: 131,568 B) re-declares every name of compiler/VIRC/{Sim2, S2, NoOvf,
Compose, NoOvfSrc} in namespace VIRC. S3's root S3.Sem3 imports VIRC.S2, so no file can import both, and crc32's x86 edge
(S3.compile_x86_proved) is unreachable from stages 1–4.

## The object
**`tools/mk_s2b_thin.py`** (committed with this file) writes `Brownfield/S2B/{Sim2T, S2T, NoOvfT, ComposeT, NoOvfSrcT}.lean`
from the ORIGINALS:
- the fat chain's renames (the three judgements to TypingB's; inferA_sound and inferT_sound to InferB's);
- only the KEPT declarations;
- `namespace VIRC` → `namespace VIRC.B`;
- the original module imported beside its thin predecessors.

KEPT is the least set closed under three rules:
- a definition or inductive whose text names a seed or a kept name;
- a theorem whose STATEMENT names one;
- every member of a `mutual` block that has a kept member.

The seeds are the five renamed names. A theorem whose statement names only shared constants is NOT copied: its original has the
same statement.

Why short names need no rewriting: Lean resolves a short name innermost-namespace first (Lean/ResolveName.lean:146–150 at
v4.32.0-rc1). Inside VIRC.B, a kept `SRel` therefore shadows VIRC.SRel, and every other name reaches VIRC.<name> as before,
ahead of the `open`s.

The generator SELF-CHECKS that each renamed original equals its fat file's body (imports aside), and refuses otherwise. So the
thin chain is a subset of a text that has already built green.

**Counts by script** (`python3 -I tools/mk_s2b_thin.py --plan --all`, rc 0, at this pin):

| file | decls | theorems | kept theorems | defs | kept defs | kept bytes |
|---|---|---|---|---|---|---|
| Sim2 | 81 | 66 | 30 | 15 | 9 | 52,726 |
| S2 | 8 | 8 | 4 | 0 | 0 | 6,806 |
| NoOvf | 23 | 17 | 13 | 6 | 0 | 20,589 |
| Compose | 5 | 4 | 2 | 1 | 0 | 4,557 |
| NoOvfSrc | 18 | 13 | 2 | 5 | 0 | 2,559 |
| **total** | **135** | **108** | **51** | **27** | **9** | **87,237** |

- The SELF-CHECK passes 5 of 5.
- No keep is forced by a `mutual` block.
- The nine kept definitions are BodyOK, VRel, EnvRel, WOut, WOutL, CodeRel, FRel2, SRel and WStepOK. Every keep's reason is
  printed in the plan.
- SURVEY-S2B-TYPING's "41 of 110" was a different closure: whole text, theorems only, seeded on BodyOK, CodeRel and SRel. It did
  not seed VRel, EnvRel or WOut, which name BodyOK. Statements naming those three account for the difference.

**Flags** (the places where the shadowing argument does NOT carry):
- F1: a kept `X.y` whose prefix X is not kept. **0.**
- F2: a dot use `.y` of such a kept `X.y`. **0.**
- Both can fire. `--plan --plant Agree.cons` reads F1 = 1 and F2 = 7 site-files (step_letE, step_load, step_store, step_app,
  step_case, step_mop, and Agree.cons itself).

## Predictions
| id | prediction | how it is read |
|---|---|---|
| TH1 | **The classification, on a second axis.** attempts/ThinCensus.lean reads the ELABORATED originals: a theorem is dependent by its type; any other constant by its type or value, or (for an inductive) a constructor's type; same seeds. `tools/thin_census_cmp.py` joins its lines with the plan's 135. Prediction: **MISSING 0, GEN-ONLY 0, LEAN-ONLY 0** (rc 0). The 60 kept are EXACTLY the Lean-dependent declarations among the 135. | the cmp output on bf-246's log |
| TH2 | **One target, no clash, no edit.** The generator (run after this pin) writes the five files at rc 0. **attempts/ThinProbe.lean, which imports NoOvfSrcT (the whole thin chain) and S3.Proved (all 18 S3 modules of the edge's closure), is GREEN at its FIRST build:** `saltbuild EXIT=0`, 0 errors in both orders, 0 sorry. No byte of the generated files is edited by hand. | EXIT line; errors both orders; `git diff` of the generated files is empty |
| TH3 | **No leak.** For EVERY constant the five thin modules declare (auxiliaries included), the probe's `THIN` line reads `leak=0`: none uses a dependent constant of the originals. THINCOUNT reads `leaks=0`. The check can fire: `PLANT probePlant leak=` reads ≥ 1. | THIN, THINCOUNT, PLANT lines |
| TH4 | **s2_init's B twin concludes the B SRel.** `S2INIT B.SRel=true SRel=false HasTypeB=true HasType₂=false`. | the S2INIT line |
| TH5 | **Not vacuous.** THINCOUNT reads `twin-dep-without-B=0`: every thin constant whose original twin is dependent uses a B constant. Each of the 60 kept names appears as a `THIN VIRC.B.<name> twin=dep B=1 leak=0` line. The axioms of VIRC.B.s2_init, VIRC.B.compile_refines_noovf and each generated `#print axioms` top are within `[propext, Classical.choice, Quot.sound]`. | THIN lines joined with the plan; axioms lines |
| TH6 | **The clash test can fail (the control).** attempts/ThinClash.lean imports the FAT chain's top (NoOvfSrcB) beside S3.Sem3. It is RED: `saltbuild EXIT=1`, and its first error is Lean's `import … failed, environment already contains 'VIRC.…' from …` (Lean/Environment.lean:2035). | EXIT line and the error text |

Build order: bf-246 (TH1) → bf-247 (TH2–TH5) → bf-248 (TH6). Builds run at P2 (O111).

**If TH1 is FALSE**, the generator's classification is corrected to agree with Lean before bf-247. The correction is recorded
here as an addendum, and TH2–TH5 are scored on the corrected output. TH1 stays FALSE as pinned.

## What would show this wrong
- **TH2 red at a name:** a resolution path the shadowing argument missed (beyond F1 and F2). The count of such sites is the real
  rate for row 579's S3 B variants, which use the same namespace trick.
- **TH3 leak > 0:** a thin statement still mentions an original typing-dependent constant. Its B twin then does not mean what
  the B chain needs.
- **TH6 green:** the probe's import header tests nothing, and TH2 is void.
