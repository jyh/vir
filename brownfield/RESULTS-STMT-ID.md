# RESULTS — STATUS-vir row 583 step 2: `#stmt_id`, the statement-identity check against G (PREDICTIONS-STMT-ID)

Scored by the 132nd vir head on local branch `brownfield-layer`. The pin, with the tool, is cf2f757. Addendum 1 (26b6e1a) fixed the
failure diagnosis and re-pinned ID3 before bf-302/303.

**The four x86 statements are G's instances, by machine.** `#stmt_id` reads crc32_x86 (C3), strlcpy_x86 (SX3), unesc_x86 (UX3)
and adler_x86 (AX2) as IDENTICAL to `S3.B.G.compile_x86_noovf`'s statement at their own arguments, each with exactly ONE change:
VRel's value argument, the program's value for G's bound `w`. The comparison is syntactic after unification, so no definitional
unfolding is taken for identity. C3 had been read by eye, because `#check` elides at depth.

| id | verdict | receipt |
|---|---|---|
| ID1 | **HOLDS** | bf-300 and again bf-302 (`saltbuild EXIT=0`): StmtIdChecks.lean:15–18 log `IDENTICAL (the allowance fired 1 time(s))` for crc32_x86, strlcpy_x86, unesc_x86 and adler_x86. So C3, SX3, UX3 and AX2 are scored by machine. |
| ID2 | **HOLDS** | StmtIdChecks.lean:19: G against itself with `noallow` logs IDENTICAL, 0 fired. |
| ID3 | **PART FALSE at bf-301, then ID3′ **HOLDS**** | bf-301: ONE error at :39, as pinned, but its path stopped at R3's `C` (an unassigned `?C`): a failed `isDefEq` rolls back its partial assignments. Fixed (`wild` diagnosis, failure messages only) and re-pinned in Addendum 1. bf-303: ONE error at :39 whose path is `body.arg.lamBody.fn.arg.arg.lamBody.arg.lamBody.arg.fn.fn.fn.arg`, two distinct free variables (`_uniq.2196 ≠ _uniq.2168`). That is character for character the re-pinned path: VRel's store argument, the planted σ against σ′. |
| ID4 | **HOLDS** | bf-301 and bf-303: ONE error at :40, "FAILS: the allowance fired 0 times, not once". |
| ID5 | **HOLDS** | StmtId 109 lines (≤ 130). 4 builds (bf-300..303, ≤ 4), `ticket P2`, on committed sources; StmtId 0.9 s, StmtIdChecks 1.2 s. The one tool defect was fixed in StmtId.lean and re-pinned as Addendum 1 before its rebuild: `git diff --name-only --diff-filter=MDR cf2f757..26b6e1a` lists exactly StmtId.lean and the predictions file (the addendum). No other existing file was edited. |

## What the tool is, and what it is not
- **It is a check of TEXT-LEVEL identity up to one named leaf change**, at the level of elaborated `Expr`s, with no printer in the
  path. Its single allowance must fire exactly once.
- **It does not check the proofs.** The `_of_gen` theorems (RESULTS-X86-GEN, -2) and adler_x86 do that.
- **Limits:**
  - It needs both statements to end in G's five tail binders.
  - Its failure path is a diagnosis, not a verdict: with `wild`, a G-side metavariable matches anything, so the path names the
    first difference OUTSIDE G's unassigned metavariables.
  - Its pass is a verdict.
