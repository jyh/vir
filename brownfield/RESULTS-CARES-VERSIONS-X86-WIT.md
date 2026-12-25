# RESULTS — STATUS-vir row 727: a closed witness of `cares_versions_x86` (PREDICTIONS-CARES-VERSIONS-X86-WIT, pinned 6c70087)

Scored by the 173rd vir head on local branch `brownfield-layer`. The order: the pin (6c70087, 2026-12-04 16:10:31); X86WitEv and
its red GENERATED and committed before any build, ADDENDUM 1 fixing the red's sites (6ed69d7, 16:14:44; the 172nd head banked
there at the helm's order); bf-460 (red, unplanned); the fix in the template, both outputs regenerated, ADDENDUM 2, committed
before the next build (fbb5db6, 2026-12-05 10:21:24); bf-461; bf-463 (the red); the census at d4f58fd.

**c-ares CVE-2016-5180's version theorem through x86 is GROUNDED.** `S2BX.cares_versions_x86_closedV` applies
`cares_versions_x86` at the name "a" with every premise discharged by a closed term: the two size functions on X86WitZv's store,
both writers on ONE two-region store σW = σZ ⊎ σQ with an output region of LQ = 3 bytes, which is both versions' room at "a"
(cntK = 3 for 1.11.0, (z + 2).toNat = 3 for 1.12.0). Through it, the three other c-ares x86 theorems it applies are GROUNDED too.

| id | measured | verdict |
|---|---|---|
| VW1 | bf-461: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`; `layW_ok`, `driverCall_w` and `cares_versions_x86_closedV` each on [propext, Classical.choice, Quot.sound]. The file built in 101 s. | **HOLDS** (green at the SECOND build of three) |
| VW2 | The four runs close by `run₂` at NZ = 1000 (`rK_eq`, `rW_eq`, `rE_eq` and X86WitZv's `rZ_eq`, each `rfl`); `#check @cares_versions_x86_closedV` (bf-461, :494) prints a proposition with NO hypothesis: a conjunction of the four functions' conclusions. | **HOLDS** |
| VW3 | `harness/headline_apps.py --sha d4f58fd --list <brownfield>/HEADLINES-BROWNFIELD-X86.tsv` (selftest 25 arms, 0 failed, same session): `cares_versions_x86`, `cares_count_x86_value`, `cares_p1_x86_value_tight` and `cares_fixed_x86_value` **GROUNDED**; UNGROUNDED **26** (was 30 at a414a5f); GROUNDED-UNLOGGED 0, OPEN 0 (logs/ground-brownfield-x86-d4f58fd.out). | **HOLDS** |
| VW4 | bf-463 (audit, LQ := 2): `saltbuild EXIT=1`, **10 errors**, not 2. The two pinned sites fired (:39:42 `roomK`, :40:47 `roomE`, `decide` proved each false). The other EIGHT are four false `rfl`s, two errors each: `rW_eq` (:445), `rE_eq` (:448), `evW` (:468), `evE` (:471). With a two-byte output region, neither writer's source run on σW returns `.ret`, so the run equations and the `Atom.eval` facts built from them are false. | **FALSIFIED as pinned** (the red fires, at more sites than pinned) |
| VW5 | 3 logs (bf-460, 461, 463) against the bound 6; P2, never ahead of a runnable O95 row (every O95 row was held); `git diff --name-only --diff-filter=MDR 6c70087..HEAD -- '*.lean' tools/` lists 0 files (X86WitEv and its template are ADDED after the pin). | **HOLDS** |

**4 of 5 HOLD; VW4 FALSIFIED as pinned.**

## VW4: what the pin missed, and what it does not change
The pin read the mutant as a statement about ROOMS (two `decide`s naming LQ). But LQ also sizes the store σQ that the writers' runs
evaluate over, and every `rfl` that evaluates a run over σW depends on it. A data mutant reds every evaluated fact that reads the
data, not only the facts that name it (a seat card names this for statement mutants; this is its data form).
The extra errors are the semantics refusing the mutant in a second place: a writer that needs three bytes does not finish in two.
Nothing here weakens the green: the red fires, and fires where the program's behaviour changes. The pin's COUNT was wrong.

## The unplanned red, bf-460 (`saltbuild EXIT=1`, 2 errors)
`maximum recursion depth has been reached` at the elaborator's `decide` of the two WRITERS' byte bounds (`bytesW_lt` :352:111,
`bytesE_lt` :355:111) at maxRecDepth 200,000; the count's bound and every other declaration elaborated, the writers' 33-block
buffer needs, stubs and canonical addresses included. Fixed by `decide +kernel` for those two (a seat card),
in the template only; both outputs regenerated (two lines each); the red's sites did not move.

## What it says, and what it does not
- `cares_versions_x86` is NOT VACUOUS: its premises hold together at a real input, for both versions and all four functions.
- Each conjunct of its conclusion is still a DISJUNCTION (DONE with the related value, or the resource exit). The witness does not
  say which side the machine takes. Row 728 lands the size function's MAIN side by evaluating the word run (no x86 run needed);
  the same method applies to these four.
- One input ("a"), one layout per store, rooms equal to the size by the witness's choice; the bytes the writers produce stay L2's.
- The census reads text, not elaborated terms (its LIMITS line); 26 brownfield x86 theorems remain UNGROUNDED.
