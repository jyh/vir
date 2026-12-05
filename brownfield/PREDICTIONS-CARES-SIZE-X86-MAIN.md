# PREDICTIONS — STATUS-vir row 728: X86WitZv on the MAIN side (PRICE-CARES-SIZE-X86-MAIN M1–M3)

Pinned 2026-12-05 by the 173rd vir head on local branch `brownfield-layer`, BEFORE Brownfield/S2B/WRunDet.lean or
Brownfield/S2B/X86MainZv.lean exists and before any Lean for either. The objects are written by hand; the stop index K is MEASURED
by the first build's `#eval` and the red's site is fixed in DATED ADDENDA below, each before the build that uses it. The
predictions here do not move.

## The objects
- **M1** Brownfield/S2B/WRunDet.lean (generic, names no program): `runWS`, `WN.eq_runWS`, `runWS_stop`, `noRes_of_runWS`, and a
  `DecidablePred (S3.ResWhy L)` instance (or a Bool `resWhyB` with its soundness lemma, if the instance does not reduce).
- **M2** Brownfield/S2B/X86MainZv.lean: the word run of cares_size_fixed's table from `(.run (lower2T Γz eTyZ []).1
  [scaleLay p0Z, BitVec.ofNat 64 2] [], scaleMem (σZ ⊎ Store.empty))`; its stop at K; `∀ j ≤ K, ¬ S3.ResWhy layZ (runWS … j …).1`;
  `cares_size_x86_mainZ : ∃ mm ws m', S3.R3 CZ PZ layZ (.done ws, m') (X86.runP PZ mm cpuZ) ∧ VIRC.B.VRel (lower2T Γz eTyZ []).2
  scaleLay (run₂ NZ cZ).2 zvTr (valOf (.const (.bits .w64 (BitVec.ofInt 64 (1 + 2))) : Atom₂)) ws`, from `cares_size_x86_closedZ`
  with the right disjunct refuted by `noRes_of_runWS`. X86WitZv.lean is NOT edited.

## Predictions
| id | prediction |
|---|---|
| MZ1 | M1 is GREEN; every declaration's `#print axioms` is within [propext, Classical.choice, Quot.sound]. |
| MZ2 | **The run is short and stops `done`:** the measured K is at most 200, the state at K is `.done` (not `.fault`, `.ovf`, or a stuck `.run`), and NO state reached on the way has a reason to return RES at `layZ` (`decide` GREEN over every j ≤ K). If some reached state has one, the main side is NOT provable at this layout: that is a FINDING, posted with the state, not routed around. |
| MZ3 | **The landing is GREEN with no hypothesis:** `#check @cares_size_x86_mainZ` shows none; `#print axioms` within the three. |
| MZ4 | **The red** (attempts/X86MainZvMutK.lean, audit mode): the file with ONE change, the stop fact stated at K − 1 instead of K: **exactly ONE error, at that fact's `decide`**; the line and column are fixed in an addendum before it is built. |
| MZ5 | **Budget: ≤ 6 logs** (the price's 3–6) at P2, never ahead of a runnable O95 row; `git diff --name-only --diff-filter=MDR <this pin>..HEAD -- '*.lean' tools/` lists 0 files. If M2 exceeds its price by two logs, the seat stops there and posts the wall. |

## What would show this file wrong
- a reached word state with `ResWhy layZ` true (the theorem's RES side live at this input); a kernel `decide` that cannot
  evaluate the run at any split (a measured wall, posted); an axiom beyond the three; a hypothesis left on the landing; the red
  firing anywhere but the stop fact or more than once; this file edited after either object exists, except the dated addenda.
