# STATUS-vir row 564: T's opt-in `--cap-var` (route T-LET's first act) — predictions pinned before any T change

Written 2026-12-01 by the 125th vir head on local branch `brownfield-layer`, after row 563 (CENSUS-S2B 46880a5).
**When this file is committed:** T (tools/llvm2s1.py) is unchanged. The only new artifacts are tools/capvar_census.py and its output
at HEAD, logs/capvar-census-HEAD.out. Every count below is read from that output, not typed.

## The object
S2's compiler takes a capability only as a variable (CENSUS-S2B): `opCode` lowers a load or store only on `.var n`, and `lower2A`
lowers a cap constant to no words. The VIR driver passes caps in Γ₀. T's layer terms do the opposite. The HEAD census over all 21 .ll
files in object*/ (16 accepted in layer mode, 4 modes each, 64 cases) finds every memory op's cap operand non-variable (1,118 of
1,118), and 1 or 2 cap constants per program. `--cap-var` will: (i) enter each pointer parameter (and a read-only global's cap) as a
Γ₀ VARIABLE named `CAP_<name>` in place of `('cap', 'ARG_<name>')`; (ii) bind every memory op's cap operand first, as
`letE (ret <operand>) (letOp op [var cv_k, …])`, a fresh name per op. T's AST is named, so no other operand moves. The interpreter
resolves `CAP_` names from its arguments, as it resolves `ARG_` today.

## Predictions
| id | prediction |
|---|---|
| TC1 | **Opt-in, default unchanged.** Without `--cap-var`, every output is byte-identical to HEAD's on every .ll in every mode (`diff_t_versions.py` HEAD against the new T: 0 differ), and every existing selftest arm stays green. |
| TC2 | **Red first.** Arm A22 is written before the pass, against a stub that accepts the flag and changes nothing. On that T, A22 is RED with HEAD's census for crc32_z and crc32_z_V1 under `--layer --no-default`: 2 cap constants and 18 non-variable operands each, and 2 and 27 with `--movechk-join`. |
| TC3 | **The pass, structurally.** With `--cap-var`, across the 64 accepted cases: 0 cap constants and 0 non-variable cap operands; each case gains exactly as many `letE` nodes as it has memory ops (1,118 in all); and stripping the inserted letEs (with each `CAP_x` read back as `('cap', 'ARG_x')`) gives back HEAD's program exactly. |
| TC4 | **The pass, semantically.** T's interpreter gives the same outcome with and without `--cap-var`: A21's 42 crc32_z_V1 runs equal the bitwise reference, and every A18 movechk fixture in every mode has the same outcome. |
| TC5 | **The Lean side, one build.** `lean_file` renders crc32_z's cap-var term with only the int parameters (`ARG_crc`, `ARG_len`). Its header states Γ₀'s order, and the file elaborates. At (crc, len) = (0, 1): `Tm.wfB 2` (two Γ₀ caps), `Tm.fnOk` and `Tm.ok2` decide `true` on the raised term. The control: `Tm.wfB 1` decides `false`, one cap short. (`Fragment.ok` is `wfB 0`, so it is false by design on an open term, and is not the test.) |
| TC6 | **Size.** crc32_z's cap-var Lean file is at most 1.25 × its plain file. |

**What would show this file wrong:** any default output that differs; a non-variable cap operand left; a semantic difference in the
interpreter; a Lean term that does not elaborate; a row edited after the T change. **Not in this row:** any L2 re-proof over the new
term, and any S2-B typing.
