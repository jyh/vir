# PREDICTIONS — STATUS-vir row 580, part (a): stages 1–4 re-pointed from the FAT B chain to the THIN one

Pinned 2026-12-02 by the 129th vir head on local branch `brownfield-layer`, BEFORE `tools/mk_repoint_thin.py` edited any file and
before any build of this row. Part (b), composing crc32_z's compiled x86 run with crc32_cv_compiled's value, is NOT in this file:
it is proof work, and it is pinned on its own after (a).

**CONDITIONAL ON ROWS 578 AND 579.** This was pinned while their builds were queued, so the three can land in one queue pass.
- **This file is VOID unless bf-249 (PREDICTIONS-S2B-X86's probe) reads `saltbuild EXIT=0`.** That requires bf-247 green and TH1
  holding.
- bf-250 runs only after bf-249's EXIT=0 (the chain enforces it). A void pin is re-pinned and never scored.

## The object
**`tools/mk_repoint_thin.py`** (committed with this file) derives its population: every module under Brownfield/ that is not a
chain file and whose import closure reaches a FAT chain module. It makes TWO kinds of edit, in place, and refuses unless each file
is clean in git:
1. `import Brownfield.S2B.<X>B` → `<X>T`;
2. in code only, each kept VIRC name `k` (and `k.…`, `VIRC.k…`) → `VIRC.B.k…`. This is mk_s3b_thin.py's rewrite; a token after
   `.` is never touched.

Every non-kept fat name is the original's name with the original's statement (its statement names no typing), so it needs no
edit.

**Counts by script** (`python3 -I tools/mk_repoint_thin.py --plan`, rc 0, at this pin): **population 8** of 134 Brownfield modules.

| module | import edits | rewrites |
|---|---|---|
| EnvCv | 1 | 7 (EnvRel 3, VRel 3, compile_refines_noovf 1) |
| InstCv | 0 | 1 (VRel) |
| SrcR | 1 | 0 |
| SrcTransfer | 1 | 0 |
| StaticsCv | 1 | 0 |
| SrcCv, SrcTyped, TransferCv | 0 | 0 |
| **total** | **4** | **8** |

TypedCv imports TypingB and Infer only, so it is outside the population.

## Predictions
| id | prediction | how it is read |
|---|---|---|
| R1 | The script, run after this pin, makes exactly the plan's 4 + 8 edits. Afterwards it prints 0 population modules still reaching the fat chain. `git diff --stat` shows 5 files changed (EnvCv, InstCv, SrcR, SrcTransfer, StaticsCv). Every changed line differs from its old self only by those 12 edits (checked by undoing them on the new text, which must give back the old text). The edit is committed before its first build. | its output; `git diff` |
| R2 | **attempts/RepointProbe.lean, importing Brownfield.S2B.InstCv (the whole stage stack) and Brownfield.S3T.Proved (the x86 edge's B twin), is GREEN at its FIRST build:** `saltbuild EXIT=0`, 0 errors in both orders, 0 sorry, and no edit beyond the script's. Stage 2's proofs keep their default heartbeat limit: NO maxHeartbeats option is added. | EXIT; errors both orders; `git diff` |
| R3 | **Statement identity.** InstCv's own `#check @Brownfield.S2BI.crc32_cv_compiled` (printed when the module builds), whitespace-flattened, equals bf-244's flattened block (logs/bf-244.log, lines 1217–1252) after exactly ONE replacement, `VIRC.VRel` → `VIRC.B.VRel`. Its axioms are within the three. The probe's `CV` line reads `B.VRel=true VRel=false`. | the two blocks, by script; CV line; axioms |
| R4 | **No leak.** Every `RP` line reads `leak=0` against the five VIRC originals' dependent constants. RCOUNT reads `modules=8 … leaks=0`. The check can fire: `PLANT rPlant leak=` reads ≥ 1. | RP, RCOUNT, PLANT lines |

## What would show this wrong
- **R2 red at a name:** a stage proof used a fat-chain fact that is NOT the original's (that would contradict the
  statement-closure argument), or a resolution path the rewrite missed.
- **R2 red on heartbeats:** the environment change moved an elaboration cost. Stage 2 sat near the default limit (bf-241).
- **R4 leak > 0:** a re-pointed statement still names an original typing-dependent constant. That constant elaborates, because
  the original is in scope, so only R4 sees it.
