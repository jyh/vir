# PREDICTIONS — STATUS-vir row 743, sum_copy's stage 3: in-range evaluation of the HARDENED term, and its typed transfer

Pinned 2026-12-05 by the 175th vir head on local branch `brownfield-layer`, BEFORE the objects below exist in the tree. Stages 0–2
are DONE (RESULTS-HARDENED-SJ-0b 4/4, SJ-1 5/5). The red's site is fixed in a dated addendum before it is built.

## The objects (tools/mk_sumcopy_fcvj_s3.py, committed with this pin)
`Brownfield/S2B/SrcSfj.lean` from SrcSf and `SrcTypedSfj.lean` from SrcTypedSf: namespace SRCF → SRCSFJ (SRCFJ is row 738's; SRCSFJ
free), SF → SFJ, the sum_copy family → `sfj…`/`Γsfj`/`eTySfj`, the modules, the TL term; StepJ imported. The plain in-range proof
steps each block by a COUNTED `vstepRS` sequence, so the hardened twin adds steps where the term grew:
- **y4R:** its 15 plain steps are, by loopF's step list, sext, toIntS, letRet, LOAD src[i], ofInt8, sext, toIntS, toIntU8, letRet,
  STORE buf[i], sext, toIntS, letRet, LOAD buf[i], ofInt8; after the 4th and the 14th: ONE `srcR_pj` step (its test in range by
  `hinr`; its else branch, the load at −1, closed by `vrunRSNJ`).
- **y0R:** 32 `vstepRS` steps for T's poison fill (16 × cap-var `letE (ret cap)` + store of −1) before the `16 < n` test.
Dry run: 2 `srcR_pj` steps, 47 `vstepRS` lines (plain 15 + 32); `tools/open_census.py --dry`: 0 findings.

## Predictions
| id | prediction |
|---|---|
| SW1 | The two committed files byte-equal to the dry run. |
| SW2 | GREEN at their FIRST build: `SRCSFJ.sfj_srcInRange`'s statement is the plain `sf_srcInRange`'s with the names mapped (no region fact, no bound on n, no cell value: hardening adds nothing to the in-range claim), `sfj_srcInRange_typed` likewise; every printed axiom set within the three; 0 `sorry`. The named risks: a step count off in y0R or y4R (a store `vstepRS` cannot take without a region fact; a position other than the 4th/14th). |
| SW3 | **The red** (attempts/SrcSfjMutF.lean, audit): y0R with 31 fill steps (one store left unstepped): **ONE error, `Application type mismatch`, at the `rfl` of y0R's `refine srcR_mop (vs := [b32 16, b32 n]) …`**: bf-543 measured this shape (an unstepped store before `refine mopR (vs := [b32 16, b32 n]) … rfl`) at that `rfl`'s column; the line and column in the addendum. |
| SW4 | Budget ≤ 3 logs at P2. `git diff --name-only --diff-filter=MDR <pin>^..HEAD -- '*.lean' tools/` lists 0. |

## What would show this file wrong
an in-range premise the hardened term needs that the plain claim does not have; a step `vstepRS` or `srcR_pj` cannot take at its
counted position; an axiom beyond the three; this file edited after the objects exist, except the addendum.
