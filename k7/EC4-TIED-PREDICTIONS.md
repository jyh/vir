# E-C4 (2) at K7: the router's x86 theorems restated TIED — predictions

Written 2026-12-07, at vir master ad6ce9f0, before any file named below exists and before any of them is built. Committed alone.
It serves erratum E-C4 (errata/ERRATA-COMPILER.md, opened in jyh/vir#133): `K7.router_x86`, `K7.router_triple_x86_p` and
`K7.router_triple_x86` state their machine clause in `compile_x86`'s untied form, so as stated R4's post-state is put on the source
run's final store and not carried to the machine's memory. The restatement is an INSTANTIATION of `S3.compile_x86_tied` (E-C1) at
the router F, inside K7-a's rule (compiler/DECLARATIONS-K7.md: only the instantiation, L3's R4, and generic L2 facts). Nothing
proved is edited, and K7.lean is not edited, so k7's default target and its counts do not move.

## The files (none exists at this commit)
- **k7/K7/TiedK.lean**: s3/S3/Tied3.lean at cd0cc707 (blob 95d035d8b4d6, equal at master), copied into namespace K7 by
  k7/tools/mk_tiedk.py, because k7 pins s3 at 859bce8, before Tied3 was born (E-C2's route for the S forms). The replacements,
  counted by the script: the header comment (Tied3 lines 1-7) becomes a header naming the copy; `namespace S3` → `namespace K7`;
  `open VIRC VIRL1 VIRL2 X86` → `open VIRC VIRL1 VIRL2 X86 S3`; `end S3` → `end K7`; the two `#print axioms S3.` → `K7.`. Every other
  line is byte-identical to the source (the script compares them).
- **k7/K7/RouterTied.lean**: `router_x86_tied` (router_x86's premises; `K7.compile_x86_tied` at F, with router_x86's arguments),
  `router_triple_x86_tied_p` (router_triple_x86_p's premises; R4's post on σ′ AND clause (1) of `router_x86_tied`) and
  `router_triple_x86_tied` (its instance at p = 0, as Addendum 8 did).
- **k7/probes/RouterTiedWit.lean**: the closed witness at the zero world.
- **k7/attempts/RouterTiedRed.lean**: the red control.
A warm-up build (k7/logs/row897-pin-001.log) builds k7's default target and the pinned imports on this machine before this
commit; it compiles no file named here.

## Predictions
- **T1 (the copy).** TiedK builds at the 859bce8 pin with no edit beyond the counted replacements: `saltbuild EXIT=0`, 0 errors
  (counted in both orders), two axiom lines, each within `[propext, Classical.choice, Quot.sound]`.
- **T2 (the router theorems).** RouterTied reaches EXIT=0 within at most 2 builds, its three axiom lines on the same three axioms.
  Its proofs name, beyond `K7.compile_x86_tied`, only what `router_x86` and `router_triple_x86_p` already name: router_x86's
  instantiation facts (`loader_ok`, `F_typed`, `F_wfB`, `F_fnOk`, `F_ok2`, `good_cap`, `F_table`, `envRel_cap1`, `F_need`,
  `F_tbl_nil`), L3's `R4`, and the generic L2 facts (`regionAt_lookup_p`, `store_empty_union_right`, `disj_empty_left`). No lemma
  about F's cells or layout is needed (the price's falsifier).
- **T3 (the statement).** Clause (1) of `router_triple_x86_tied_p` reads: R4's post-state `RegionAt p 87 (postF f p) σ′` (as now),
  and ∃ mm, either a DONE word state `(.done ws, m′)` REACHED by the word run in k steps, k + 3 ≤ mm, R3-related at the machine
  after mm steps, with `VRel … σ′ tcap (valOf w) ws` and `Layout σ′ scaleLay ∧ MemRel scaleLay σ′ m′`; or an OVF word state
  reached by the word run in k steps, k + 3 ≤ mm, R3-related; or RES at a reached word state with `ResWhy`.
- **T4 (the witness).** At the zero world σZ and the checked rig RZ (probes/RouterWit.lean's, copied by script),
  `router_triple_x86_tied` applies with every premise discharged at the concrete run `hs1`. A MAIN-side theorem lands on the DONE
  disjunct with the memory relation at the concrete final store σ1: OVF is refuted by RUNNING the machine (its step count is
  measured first by a scratch evaluation and read into the file by script; the machine is at the return point exactly once, with
  DONE), and RES by `resWhy_false` at RZ's ENV and STACK premises. EXIT=0 within at most 3 builds (the scratch measurement
  included), every printed axiom line standard.
- **T5 (the red).** RouterTiedRed = RouterTied with clause (1)'s memory relation moved to the INITIAL store (`MemRel scaleLay σ m′`)
  in `router_x86_tied` only: EXIT=1, with errors only at `router_x86_tied` (its proof) and at `router_triple_x86_tied_p` (which
  applies it); `router_triple_x86_tied`, which applies the unchanged `_tied_p`, has none. Its exact sites are pinned in its own
  commit, before its build.
- **T6 (the cost).** 5 to 8 logged builds of these files, row897-pin-001 not counted (the price: 4 to 8, by precedent).

## What would show these wrong
A Tied3 lemma that needs an s3 change after 859bce8 (T1 fails at the pin); `MemRel` failing to pass through
`router_triple_x86_p`'s region reasoning without a lemma about F's cells (T2's falsifier; it would break K7-a's rule, and K7's
second conjunct would then be reported against K7); a witness that cannot reach the DONE disjunct (T4).

## What these do not decide
K7's second conjunct is not re-scored here. The author re-read it HOLDS on its declared test (DECLARATIONS-K7 Addenda 7-8), and
that test is weaker than amend-23's words. Whether the tied form is the conjunct's reading is a non-author read's to decide; this
file only builds the statement that reading would need.
