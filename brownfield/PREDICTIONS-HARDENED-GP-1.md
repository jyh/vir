# PREDICTIONS — STATUS-vir row 740: ground the 1.11.0 writer in the z + 2 room, hardened and plain

Pinned 2026-12-05 by the 175th vir head on local branch `brownfield-layer`, BEFORE the objects below exist in the tree and before
any Lean for them. Row 739 left one hardened headline UNGROUNDED (`cares_p1_x86j_value`, RESULTS-HARDENED-VJ-4), and its plain twin
`cares_p1_x86_value` has been UNGROUNDED since row 727. Price: 2–4 logs. Reds' sites are confirmed in a dated addendum after the
objects exist and before the reds are built.

## Measured before the pin (not predictions)
- The plain list's census at 9159f9f (`harness/headline_apps.py --list HEADLINES-BROWNFIELD-X86.tsv`): 32 headlines, **6
  GROUNDED, 26 UNGROUNDED**, `cares_p1_x86_value` UNGROUNDED. The hardened list at 5c5e0ed: 5 GROUNDED, 1 UNGROUNDED (VJ-4).
- tools/mk_cares_p1_ground.py (committed with this pin), dry run: X86WitEjP 36 explicit arguments (the hardened theorem's, `hbyte`
  among them), 38 lines, 2,551 B; X86WitEvP 35, 37 lines, 2,490 B; each argument list parsed from the theorem's statement and
  mapped by one table (rc 2 on a miss either way). `tools/open_census.py --dry` over both: 0 findings.

## The objects
`Brownfield/S2B/X86WitEjP.lean` (namespace S2BXJ, on V2's store and finishing run, fuel NJ) and `X86WitEvP.lean` (namespace S2BX,
on row 727's, fuel NZ): an `example` applying the theorem at "a" in the room Lq := (1 + 2 : Int).toNat (row 727's `roomE`); the
closed application at the 1.11.0 writer's finishing run (`aW`, `cW`); a walk `okWjE` / `okWE` from this room's start state at fuel
2000; the main side `cares_p1_x86j_mainP` / `cares_p1_x86_mainP` by `left_of_noRes`. The reds `attempts/X86WitE{j,v}PMutF.lean`:
the walk's fuel 2000 → 10.

## Predictions
| id | prediction |
|---|---|
| HP1 | Both files byte-equal to the dry run. |
| HP2 | GREEN at their FIRST build (one build, both targets): `okWjE`, `okWE`, `cares_p1_x86j_mainP`, `cares_p1_x86_mainP` on the three axioms; each main side's `#check` prints one `∃ mm ws m', S3.R3 … (.done ws, m') … ∧ VIRC.B.VRel …` with no `∨` and no `ResWhy`; 0 `sorry`. |
| HP3 | **Red 1** (attempts/X86WitEjPMutF.lean, audit): ONE error, at okWjE's `decide`, **:29:74** (the tool's print from the mutant text). **Red 2** (attempts/X86WitEvPMutF.lean): ONE error at okWE's `decide`, **:28:70**. |
| HP4 | The census re-run at the objects' commit: the hardened list **6 GROUNDED, 0 UNGROUNDED**; the plain list **7 GROUNDED, 25 UNGROUNDED** — exactly `cares_p1_x86_value` moves, nothing else. |
| HP5 | Budget ≤ 4 logs at P2. `git diff --name-only --diff-filter=MDR <pin>^..HEAD -- '*.lean' tools/` lists 0. |

## What would show this file wrong
a store fact of row 727's that does not fit the 1.11.0 writer's theorem at this room; a state on the walk with a reason to return
RES; a census change beyond the one row; an axiom beyond the three; this file edited after the objects exist, except the addendum.

## ADDENDUM 1 — the build, the reds' sites (2026-12-05 13:13 PST, before the reds are built)
- **bf-540** (both targets): `saltbuild EXIT=0` at the FIRST build, 0 errors in both orders, 0 `sorry`; `okWjE`,
  `cares_p1_x86j_mainP`, `okWE`, `cares_p1_x86_mainP` on [propext, Classical.choice, Quot.sound]; each main side's `#check`, counted
  in its own block of the log: one `∃ mm ws`, one `done ws`, one `VRel`, 0 `∨`, 0 `ResWhy`.
- **The reds**, confirmed from the committed mutants by codepoint column: X86WitEjPMutF **:29:74**, X86WitEvPMutF **:28:70** (each
  the walk's `decide`), as the pin stated. No prediction moves.
