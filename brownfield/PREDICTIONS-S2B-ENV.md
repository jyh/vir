# PREDICTIONS — STATUS-vir row 573, stage 1: EnvRel, Layout and MemRel for crc32_z's S2B instance (SURVEY-S2B-SEMANTIC §1–§2)

Pinned 2026-12-01 by the 127th vir head on local branch `brownfield-layer`, after SURVEY-S2B-SEMANTIC (6bb70e8) and BEFORE any Lean
for this stage. The stage discharges three of compile_refines_noovf's four semantic premises for the instance
`Γ₀ = Γc`, `Δ₀ = [true, true]`, `e = eTy crc len`, `τ = cvTr`, `vs = [cap g, cap b]`. `hsrc` (SrcInRange) stays a hypothesis
and is a later stage.

## The objects (each committed BEFORE its first build)
- `tools/mk_s2b_loader.py`: it writes `Brownfield/S2B/LoaderB.lean` from `k5/K5/Loader.lean`. The tool makes exactly four
  substitutions, each required to match exactly once, or it refuses with rc 2:
  - a generated-file header line;
  - `import VIRC.NoOvfSrc` → `import VIRC.Layout`. The original NoOvfSrc imports Sim2, which Sim2B re-declares.
  - `namespace K5` / `end K5` → `Brownfield.LoaderB`;
  - an appended `#print axioms` for `loader_ok`.
- `Brownfield/S2B/EnvCv.lean` (by hand):
  - `envRel_cap2`, generic in the table, the layout and the two caps;
  - `cv_compile_noovf`, compile_refines_noovf at the instance. `he` comes from envRel_cap2, `hl`/`hm` from `loader_ok`, and the
    type and static premises from rows 570–571. The hypotheses are σ.WF, Placed σ, CellsInR σ, the two `σ.R` lookups,
    inRange crc, inRange len, and hsrc.
- `tools/import_closure.py`: the transitive import closure over the tree's sources (SE6).

## Predictions
| id | prediction | how it is read |
|---|---|---|
| SE0 | **RED FIRST, the import clash.** EnvCv is built FIRST with StaticsCv as committed at 35f5619, which imports the original `VIRC.Compose`. That build is RED (EXIT ≠ 0). Its first error is an import conflict, "environment already contains", naming a `VIRC.` declaration that both an original module and its B copy declare. EnvCv prints no `#print axioms` line. This tests the 126th head's untested sentence ("cannot be imported together"). | the log's error lines, read in both orders |
| SE1 | The port changes no proof line. Undo the tool's four substitutions on LoaderB.lean, and `diff` against k5/K5/Loader.lean is empty. The refusal control: the tool run on a copy of Loader.lean with its import line deleted exits rc 2 and writes nothing. | `diff`, and the tool's rc |
| SE2 | LoaderB is GREEN at its FIRST build (it builds inside SE0's build, since EnvCv imports it), with 0 edits. `Brownfield.LoaderB.loader_ok` prints axioms within `[propext, Classical.choice, Quot.sound]`. | the axioms line in SE0's log |
| SE3 | **The fix (F1):** StaticsCv's ONE import line is re-pointed from `VIRC.Compose` to `Brownfield.S2B.ComposeB`, which declares `VIRC.instL` by the same text. Nothing else in the file changes (`git diff` reads one line out, one in). It rebuilds GREEN, and its six `#print axioms` lines read `[propext]` exactly as at bf-208. | `git diff --stat`, the six axioms lines |
| SE4 | After F1, EnvCv is GREEN within ≤ 3 builds counted from the first build after F1. `envRel_cap2` and `cv_compile_noovf` print axioms within the three. EnvCv is ≤ 70 lines. | EXIT lines, axioms lines, `wc -l` |
| SE5 | **A mutant, pinned after the green and before its run.** In cv_compile_noovf's statement, ρw₀ is written in the SWAPPED cap order (b's words, then g's). The build is RED with EXACTLY ONE error, at envRel_cap2's application. The line:col is computed from the mutant file at the pin, never typed. | the error lines, both orders |
| SE6 | `tools/import_closure.py` over brownfield, compiler, l1, l2, s3 and bridge. After F1, EnvCv's closure contains NONE of VIRC.Compose, VIRC.S2, VIRC.Sim2, VIRC.NoOvf or VIRC.NoOvfSrc, and contains Brownfield.S2B.Sim2B and ComposeB. The control is StaticsCv at 35f5619 (read by `git show` into a scratch root), whose closure contains VIRC.Compose. | the tool's IN/out lines |

## What would show this wrong
- SE0 is GREEN: the B copies do not clash, F1 is unnecessary, and the 126th head's limit sentence was false.
- SE1's diff is not empty, or SE2 needs an edit: the layer moved something loader_ok reads, despite the 0-commit census.
- SE3 needs a second edit: StaticsCv used more of the original Compose than `instL`.
- SE5 reds at a different argument or with two errors: the arguments were matched by something other than their order.

## Limits
- `hsrc` is not discharged here. This stage's theorem is conditional on SrcInRange (SURVEY §3, later stages).
- Builds are brownfield (O111): ticket P2.

## SE5 PIN (written after bf-215 GREEN of EnvCv and BEFORE the mutant was built)
- Mutant: `attempts/EnvCvMutSE5.lean`, made by one `sed` from EnvCv.lean (its ρw₀ list in the SWAPPED cap order). `diff` reads exactly ONE changed line.
- **Pinned: ONE error, at 37:20**, the open paren of `(envRel_cap2 hg hb)`, located by `awk index()` on the mutant file, not typed. 37:21 (the head identifier) is scored as the same argument, with its column off by one. Any other line, or a second error, makes SE5 FALSE.
