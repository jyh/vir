# PREDICTIONS — STATUS-vir row 579: S3's B variants for crc32's x86 edge, over the THIN B chain

Pinned 2026-12-02 by the 129th vir head on local branch `brownfield-layer`, BEFORE `tools/mk_s3b_thin.py` wrote any Lean file
and before any build of this row.

**CONDITIONAL ON ROW 578.** This was pinned while row 578's builds (bf-246 … bf-248, PREDICTIONS-S2B-THIN) were queued on the
fleet lock, so that this row's build could follow without a second queue cycle. Its object is generated FROM row 578's generator
(the 60 kept VIRC names are re-derived by running it), so:
- **this file is VOID if bf-247 is not `saltbuild EXIT=0`, or if TH1 is FALSE;**
- bf-249 runs only after bf-247's EXIT=0 (the chain enforces it);
- a void pin is replaced by a new pin after row 578's correction. It is never scored.

## The object
**`tools/mk_s3b_thin.py`** (committed with this file) writes `Brownfield/S3T/{Sem3, Cross3, NoFault, Proved}.lean` from the
originals in s3/S3.

S3 sits in `namespace S3` with `open VIRC`, so row 578's nested-namespace shadowing does not reach it. An `open VIRC.B` beside
`open VIRC` would make every kept short name ambiguous. So the generator does three things:
- KEPT (S3) = row 578's rule over the 18 modules of S3.Proved's closure, seeded on the ORIGINAL judgement names and the 60 kept
  VIRC names;
- `namespace S3` → `namespace S3.B` (a kept S3 name shadows S3.<name>; every other S3 name reaches S3.<name> as before);
- ONLY in kept text, every identifier token that is a kept VIRC name `k` (or begins with `k.`, or is `VIRC.k…`) becomes
  `VIRC.B.k…`, fully qualified. A token after `.` (field or constructor notation) is never rewritten: it resolves by its
  receiver's B type.

Imports are the original module, plus the thin modules (VIRC and S3) in its transitive import closure.

**Counts by script** (`python3 -I tools/mk_s3b_thin.py --plan`, rc 0, at this pin):
- **14 of 529 S3 declarations are kept, all theorems, 26,050 B:**
  - Sem3 9 of 15: srel_reach, wout_word_enc, mop_args_enc, mopCanon_of, stepSem_of_srel, noAF_of_srel, srel_reach_R,
    s3_refines_from_s2, s3_refines_from_s2B;
  - Cross3 2 of 2: lift3, compile_x86;
  - Proved 2 of 3: lift3u, compile_x86_proved;
  - NoFault 1 of 2: word_no_fault.
- Every other S3 module keeps 0, including Sim3 (205 KB), Need3 and Step3: their SRel mentions are in proofs, not
  statements.
- **31 rewrites over 12 VIRC names:** SRel 10, EnvRel 3, VRel 2, s2_init 2, compile_refines 3, sim2_step 2, WOut 1, wout_int 1,
  WOutL 2, opd_sim 2, opdL_sim 1, cap_lookup 2. Each is listed in the plan by theorem.
- No S3 name equals a kept VIRC name.
- No S3 declaration in the four modules is named with an explicit `VIRC.`, `VIRL` or `_root_` path: 0 of each, against a control
  of 15 in Sem3.
- F1 = F2 = 0.
- A dry run of the writer in a scratch mirror wrote 4 files, 29,791 B (Sem3 13,408, Cross3 6,789, Proved 6,420, NoFault 3,174).
  Their imports and every VIRC.B token were read: the 31 sit in statements and proof calls, none in a comment or a field use.

## Predictions
| id | prediction | how it is read |
|---|---|---|
| X1 | The generator, run after this pin, writes the four files at rc 0 with the plan's 14 kept theorems and 31 rewrites. They are committed before their first build. | its output; git |
| X2 | **attempts/S3TProbe.lean (importing Brownfield.S3T.Proved, so S3.Proved and the thin chain too) is GREEN at its FIRST build:** `saltbuild EXIT=0`, 0 errors in both orders, 0 sorry. No byte of the generated files is edited. | EXIT; errors both orders; `git diff` empty |
| X3 | **No leak.** Every `S3T` line reads `leak=0` against ORIG, the dependent constants of the five VIRC originals and of every S3 module. S3TCOUNT reads `leaks=0`. The check can fire: `PLANT xPlant leak=` reads ≥ 1. | S3T, S3TCOUNT, PLANT lines |
| X4 | **The edge's B twin is stated over the B chain.** `X86 B.EnvRel=true EnvRel=false B.VRel=true VRel=false HasTypeB=true HasType₂=false`. | the X86 line |
| X5 | **Not vacuous, and the axioms.** S3TCOUNT reads `twin-dep-without-B=0`. Each of the 14 kept names has an `S3T S3.B.<name> twin=dep B=1 leak=0` line. The axioms of S3.B.compile_x86_proved and S3.B.word_no_fault are within `[propext, Classical.choice, Quot.sound]`. | lines joined with the plan; axioms |

## What would show this wrong
- **X2 red:** a resolution path the rewrite missed. The error sites are counted, and that count is the real rate for row 580's
  re-pointing, which uses the same rewrite.
- **X3 leak > 0:** a kept statement still names an original dependent constant (a missed rewrite that elaborates anyway, because
  the original is in scope). Only X3 can see this: X2 would be green.
