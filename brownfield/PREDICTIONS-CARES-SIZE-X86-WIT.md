# PREDICTIONS — STATUS-vir row 725: a closed witness of `cares_size_x86_value` (PRICE-BROWNFIELD-X86-WITNESS W1–W6)

Pinned 2026-12-04 by the 172nd vir head on local branch `brownfield-layer`, BEFORE Brownfield/S2B/X86WitZv.lean exists and before
any Lean for it. The object is written by hand (no generator), so the red's exact line is fixed in a DATED ADDENDUM below, after
the file is written and BEFORE the red is built; the predictions here do not move.

## The object (one file, `Brownfield.S2BX`, name chosen so tools/s2b_stage_census.py files it as cares_sz stage 4)
- **W1** the name "a" at **p0 = 0x0C000000** (bytes 97, 0; z = 1, Ln = 2), `fnZ a = if a = p0 then 97 else 0`; the store `σZ`
  (R = {p0 ↦ 2}, H = {p0 ↦ 97, p0 + 1 ↦ 0}) and the frame `Store.empty`; `RegionAt p0 2 fnZ σZ`, `Store.Disj`, `WF`, `Placed`,
  `CellsInR`, the lookup; the five source facts hz0 hzL hzero hnz hz63.
- **W2** `layZ`: row 521's `layU` with `env0 := envTop − 16` (two argument words) and `live := VIRBridge.Live (σZ ⊎ Store.empty)
  scaleLay` (the store's own live cells, 8·p0 and 8·p0 + 8 = 0x60000000, 0x60000008, outside ENV/STACK/BUF/CB). `layZ_ok`: the
  13 fields that never read `live` by layU's proofs; the four live-disjointness fields from the two live words; `live_sep` by
  `sep_of_layout` of `loader_ok`. `hlive` is then the identity.
- **W3** `cpuZ`: row 521's machine words (return address, envLo, stkLo) plus the region's two words at their scaled addresses and
  the argument words [scaleLay p0, 2] at env0; `driverCall_z : S3.DriverCall layZ [scaleLay p0, BitVec.ofNat 64 2]
  (scaleMem (σZ ⊎ Store.empty)) cpuZ` (its `rep` and `words` fields are the new ones).
- **W4** the code facts for `eTyZ` at `ilen15` and `base0` (the byte count, the two buffer needs, the stub, canonical addresses),
  by the land11 pattern; they do not depend on the input. If a buffer need exceeds layU's 16, `bufN` is raised in layZ (said in
  RESULTS).
- **W5** `cares_size_x86_runZ`: `cares_size_x86_value` at all of the above; its remaining explicit hypotheses are exactly the
  source run and `Atom.eval` (land_x86_run11's level).
- **W6** `cares_size_x86_closedZ`: no hypothesis at all: the source run is `run₂ N` of the instance with `run₂_steps`, its end
  `.ret` and its `Atom.eval` closed by evaluation.

## Predictions
| id | prediction |
|---|---|
| WZ1 | W1–W4 are GREEN; every declaration's `#print axioms` is within [propext, Classical.choice, Quot.sound]. |
| WZ2 | **W5 GREEN:** `#check @cares_size_x86_runZ` shows exactly two explicit hypotheses, the `Steps₂` run and the `Atom.eval`. No x86 premise is left open. |
| WZ3 | **W6 GREEN:** `cares_size_x86_closedZ` has NO hypothesis, and `harness/headline_apps.py --list brownfield/HEADLINES-BROWNFIELD-X86.tsv` at its commit reads `cares_size_x86_value` **GROUNDED** (it was UNGROUNDED at 3ff6128). |
| WZ4 | **The red** (attempts/X86WitZvMutW.lean, audit mode): the file with ONE change, the second argument word in cpuZ's memory written as 3 instead of 2 (Ln): **exactly ONE error, in `driverCall_z`'s `words` field**; the line and column are fixed in the addendum before it is built. |
| WZ5 | **Budget: ≤ 10 logs** (the price's 8–10) at P2, never ahead of a runnable O95 row; `git diff --name-only --diff-filter=MDR <this pin>..HEAD -- '*.lean' tools/` lists 0 files. If W4 or W6 exceeds its step's price by two logs, the seat stops there and posts the wall with W5's level. |

## What would show this file wrong
- a premise of `cares_size_x86_value` that no closed term discharges at this input (the theorem would be vacuous here, which is
  a FINDING to post, not routed around); an axiom beyond the three; a hypothesis left on W6; the red firing anywhere but
  `words` or more than once; this file edited after X86WitZv exists in the tree, except the dated addendum for the red's site.

## ADDENDUM 1 — the red's site (2026-12-04 16:04 PST, before any build of either file)
X86WitZv.lean is written (332 lines; the census: 0 findings; no new import clash against Item5X86Ev's closure set). The red,
attempts/X86WitZvMutW.lean, is the file with ONE line changed by an anchored replacement (the anchor occurs once; `diff` prints
line 217 only): the argument word at env0 + 8 written as 3. **WZ4's site: :239:14**, the `decide` of `| 1, _ => decide` in
`driverCall_z`'s `words` field (:235). No prediction above moves.

## ADDENDUM 2 — bf-457 red, and the red's site moved (2026-12-04 16:06 PST, before the red is built)
**bf-457 (X86WitZv, the first build): `saltbuild EXIT=1`, 6 errors, none of them the witness's content:** `interval_cases` is not
imported in this closure (liveZ_eq, :128:3 and its unsolved goal :124:88); `decide` refused three goals with a free variable (the
`words` arms' list-index proofs, :238:14 and :239:14; `1 ≤ ilen15 x` at :287:99 and :322:99). Every other declaration elaborated,
the code facts and the `run₂` evaluation included. Fixed by a `match` for `interval_cases`, `simp only [List.getElem_cons_*]`
before each `decide`, and row 526's ascription `(by decide : 1 ≤ 15)`; 333 lines. The red is regenerated from the fixed file
by the same anchored replacement (line 218 only). **WZ4's site is now :240:74**, the `decide` of `| 1, _ =>` in `words` (:236).
