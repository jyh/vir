# PREDICTIONS — STATUS-vir row 583 step 2: `#stmt_id`, the statement-identity check against G

Pinned 2026-12-02 by the 132nd vir head on local branch `brownfield-layer`, BEFORE any build of the tool or its checks. The tool's
text is committed WITH this pin (as the generators of the earlier stages were): Brownfield/StmtId.lean,
Brownfield/S2B/StmtIdChecks.lean, tools/mk_stmtid_reds.py and its output attempts/StmtIdReds.lean.

## The object
- **Design:** SURVEY-STMT-ID and its Addendum 1, which made changes (a) and (b) a theorem, G. After step 1b (RESULTS-X86-GEN-2),
  every x86 statement shares G's last five binders and its body. So the tool needs only the survey's leaf allowance, at one site.
- **`#stmt_id G B`** (Brownfield/StmtId.lean, MetaM, 106 lines):
  - G's binders are opened as metavariables, and B's as free variables (`forallMetaTelescope`, `forallTelescope`).
  - **THE ONE ALLOWANCE:** in B's body, `VIRC.valOf X` with X not the bound `w` is rewritten to `valOf w`. It must fire EXACTLY
    once.
  - The five tail binder types and the body are unified, then compared SYNTACTICALLY (`==`) after `instantiateMVars`. A failure is
    a logged ERROR with the first differing path; a pass is an info line.
  - `noallow` turns the allowance off. For a `def … : Prop`, the statement is its value.
- **Checks** (Brownfield/S2B/StmtIdChecks.lean): crc32_x86 (C3), strlcpy_x86 (SX3), unesc_x86 (UX3) and adler_x86 (AX2) against
  G, and the control.
- **Reds** (attempts/StmtIdReds.lean, by tools/mk_stmtid_reds.py):
  - R1 copies adler_x86's statement by script into `r1Stmt : Prop`, with ONE planted change: VRel's store `σ'` read as `σ`;
  - R2 checks G against itself with the allowance on.

## Predictions
| id | prediction |
|---|---|
| ID1 | **The four statements pass, by machine:** each of the four checks logs `IDENTICAL (the allowance fired 1 time(s))`. That scores C3, SX3, UX3 and AX2. C3 was read by eye, because `#check` elides at depth. |
| ID2 | **R3, the control:** G against itself with `noallow` logs IDENTICAL, with 0 fired. |
| ID3 | **R1 is caught:** ONE error, at StmtIdReds.lean:39, "FAILS: body: …", a path into the done branch's `VRel` (σ vs σ'). |
| ID4 | **R2 is caught:** ONE error, at StmtIdReds.lean:40, "FAILS: the allowance fired 0 times, not once". |
| ID5 | **Budget:** StmtId ≤ 130 lines. ≤ 4 builds at P2 on committed sources (the checks module, then the reds as an audit). 0 edits to existing files. A tool defect is fixed in StmtId.lean and RE-PINNED as an addendum here before the rebuild. |

## What would show this file wrong
- a check that passes with a planted change, or passes only by unfolding (the syntactic re-check is the guard);
- a program that needs a second allowance;
- a red at a site other than the one pinned.

## Addendum 1 (after bf-300/301, before bf-302; ID5's provision for a tool defect)
- **Read at bf-300/301:**
  - ID1, ID2 and ID4 held as pinned: four IDENTICAL, each with the allowance fired 1 time; the control IDENTICAL, fired 0; and R2
    one error at :40, "fired 0 times".
  - **ID3 held at its site and count, but NOT as to its path.** R1 gave ONE error at :39, as pinned. Decoded, its reported path
    (`body.arg.lamBody.fn.arg.arg.lamBody.arg.lamBody.fn.arg.fn.fn.fn.fn.arg`) ends at R3's `C` argument, an UNASSIGNED `?C`
    against B's `C`. It does not reach VRel's σ′.
  - **The cause:** a failed `isDefEq` rolls back its partial assignments, so the diagnostic diff ran on a G body that still held
    metavariables, and it stopped at the first of them.
- **The fix, in Brownfield/StmtId.lean:** `firstDiff` takes `wild`. With it, a metavariable on G's side matches anything. Only the
  two FAILURE messages pass `wild := true`. The syntactic re-check after a successful unification stays strict, so the identity
  verdict is unchanged.
- **Re-pinned for bf-302 (the checks) and bf-303 (the reds):**
  - ID1, ID2 and ID4 are unchanged.
  - **ID3′:** R1 is ONE error at :39 whose path ends at VRel's store argument,
    `body.arg.lamBody.fn.arg.arg.lamBody.arg.lamBody.arg.fn.fn.fn.arg`, two distinct free variables (σ′ against σ).
