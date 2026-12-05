# PREDICTIONS — STATUS-vir row 727: a closed witness of `cares_versions_x86` (row 722's corollary) at the name "a"

Pinned 2026-12-04 by the 172nd vir head on local branch `brownfield-layer`, BEFORE Brownfield/S2B/X86WitEv.lean exists and before
any Lean for it, after row 725 (RESULTS-CARES-SIZE-X86-WIT: `cares_size_x86_value` GROUNDED). Hand-written, so the red's exact
sites are fixed in a DATED ADDENDUM after the file is written and before the red is built; the predictions do not move.

## Why
Row 724's census found the corollary UNGROUNDED: it applies four x86 theorems and discharges none of their x86 premises. Row 725
grounded one of the four. This row asks the corollary itself: do its 100 explicit premises hold together for a real input?

## The object (`Brownfield.S2BX`, imports X86WitZv and Item5X86Ev; census class cares_enc stage 4)
- **Shared:** the name "a" at p0Z with fnZ (X86WitZv), z = 1, Ln = 2; the output region at **q1 = 0x0D000000** (scaled
  0x68000000) with contents fq = 0; the shared facts hK (`cntK p0Z fnZ 1 < 2 ^ 31`), hlab, hz63 and hoff (row 709's closed
  instance's proofs, at p0Z).
- **₁ count and ₃ size:** X86WitZv's store σZ, layout layZ, cpuZ and driverCall_z as they are (the two size functions take the
  same two argument words); new: the count's code facts for eTyK.
- **₂ the 1.11.0 writer (room cntK) and ₄ the 1.12.0 writer (room (z + 2).toNat):** at "a" both rooms are 3, so ONE store
  σW = σZ ⊎ σQ (σQ: q1's three cells, by `Store.fill`) and ONE layout `layW` (env0 four words below envTop, live = σW's five cells)
  and ONE `cpuW` (the driver's words, the five cells, the four argument words) serve both, through lemmas GENERIC in the room
  length L with a hypothesis `L = LQ` (LQ := 3), discharged by `decide` at L := cntK p0Z fnZ 1 and at L := (1 + 2).toNat.
  New: the two writers' code facts (eTyW, eTyE; 33 blocks each, the risk).
- **The closed instance:** an `example` applying `cares_versions_x86` at every argument (the instrument's GROUND); and each of the
  four conjuncts at its own finishing run by `run₂` (`cares_versions_x86_closedV`, four runs, no hypothesis left).

## Predictions
| id | prediction |
|---|---|
| VW1 | X86WitEv is GREEN within ≤ 3 builds; every printed `#print axioms` within [propext, Classical.choice, Quot.sound]; 0 `sorry`. |
| VW2 | The four runs close by `run₂` at the bound NZ = 1000 (each reaches `.ret`); `cares_versions_x86_closedV` has NO hypothesis. |
| VW3 | `harness/headline_apps.py` at the commit reads `cares_versions_x86` **GROUNDED**, and with it `cares_count_x86_value`, `cares_p1_x86_value_tight` and `cares_fixed_x86_value`; UNGROUNDED falls from 30 to **26**. |
| VW4 | **The red** (attempts/X86WitEvMutR.lean, audit mode): LQ := 2 (the output region two bytes long). **Exactly TWO errors**, the two `decide`s that equate the rooms with LQ (cntK = 3 and (z + 2).toNat = 3 against 2): a two-byte region is neither version's room. Sites fixed in the addendum. |
| VW5 | **Budget ≤ 6 logs** at P2 (row 725 took 3 for one function; the writers' code facts are the risk); `git diff --name-only --diff-filter=MDR <this pin>..HEAD -- '*.lean' tools/` lists 0 files. Over budget by two: stop and post the wall with what holds. |

## What would show this file wrong
- a premise of `cares_versions_x86` that no closed term discharges at "a" (a FINDING: post it, do not route around it); an
  axiom beyond the three; the red firing anywhere but the two room equations, or a count other than two; this file edited after
  X86WitEv exists in the tree, except the dated addendum.
