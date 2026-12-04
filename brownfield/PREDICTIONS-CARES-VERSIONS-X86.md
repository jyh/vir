# PREDICTIONS — STATUS-vir row 722, the version corollary at x86: row 709's `cares_versions` through the four x86 theorems

Pinned 2026-12-04 by the 172nd vir head on local branch `brownfield-layer`, BEFORE Item5X86Ev exists in the tree and before any
build for it. All four c-ares functions are through x86 (RESULTS-CARES-SIZE-X86, -COUNT-X86, -ENCODE-FIXED-X86, -ENCODE-X86,
-ENCODE-X86-TIGHT). PRICE-CARES-ITEM5-X86 priced this stage at 2–3 logs.

## The object (tools/mk_cares_versions_x86.py, never retyped)
- **`Brownfield/S2B/Item5X86Ev.lean`** (`Brownfield.S2BX`, 134 lines, 11,519 B), one theorem, **`cares_versions_x86`**:
  - its SHARED binders are L2's `cares_versions` binders (GreenCaresVersions.lean), parsed from that statement: 14 names
    (q0 name z Ln fq fn hz0 hzL hzero hnz hK hlab hz63 hoff). The generator checks that every x86 theorem's binders before its
    store are shared ones OF THE SAME TYPE TEXT, or one of the four it discharges (Lq, hOutL, hroom, hz64); rc 2 otherwise.
  - then each x86 theorem's binders from `(σ σf : Store)` on, its store, layout, code and cpu, every name bound there
    (derived from those binders: 27 for a size function, 28 for a writer) subscripted: ₁ `cares_count_x86_value` (X86Kv),
    ₂ `cares_p1_x86_value_tight` (X86TightEv) at **Lq := cntK name fn z**, ₃ `cares_size_x86_value` (X86Zv),
    ₄ `cares_fixed_x86_value` (X86Fv) at **Lq := (z + 2).toNat**. Lq is instantiated 4 times in each writer (hP, hqR, hD, and
    the conclusion's resource-exit run).
  - **100 explicit binders** (14 + 21 + 22 + 21 + 22) and **24 implicit** (6 per conjunct), counted from the dry run by the
    generator's own parser; the conclusion is (₁ ∧ ₂) ∧ (₃ ∧ ₄), L2's order; the two writers' values are the SAME text,
    `valOf (bv32 (retC (enc (bsR name fn z 0))))`.
  - the proof: three `have`s whose types are the x86 binder types at the instance, each proved by L2's line (hOutL from
    `cares_rel name fn z hoff` and omega; hz64 by `Int.lt_trans hz63 (by decide)`; hroom by omega), then ONE `exact` of the
    pair of pairs, each theorem applied to its explicit binder names in order, parsed from its own statement.
  - imports the four x86 files and `Brownfield.GreenCaresRel` (for `cares_rel`; it is in none of the four closures).
- **`attempts/Item5X86EvMutR.lean`** (the red): the same generator with `--mutant`: ₄, the FIXED writer, at the VULNERABLE
  count's room (Lq := cntK name fn z). The diff against Item5X86Ev is 6 lines, every one the instance (hP₄, hqR₄, hD₄, the
  conclusion's run, the hroom have, the application).

## Measured before this pin (no Lean)
- The dry runs: Item5X86Ev 134 lines 11,519 B; Item5X86EvMutR 134 lines 11,537 B.
- tools/open_census.py on the dry Item5X86Ev: **0 findings** (10 named opens, 1 declaration, closure 225 indexed files).
- Import clash: within the new closure, full names declared in 2+ files: 37, the SAME SET (cmp) as Item5X86Up's closure, which
  built green; they are the index's known copies (Sim2T, NoOvfT, TypedS/TypedCv namespaces it flattens). 0 new.
- After subscripting, 0 unsubscripted occurrences of σ σf hP hD cpu Ly C p Lq in the statement (word-bounded count).
- tools/s2b_stage_census.py classifies `Brownfield.S2B.Item5X86Ev` as cares_enc, stage 4, proof, and
  `attempts/Item5X86EvMutR.lean` in audit mode as cares_enc, stage 4, red (rules; read from its `classify`).
- The red's site: `  have hroom : z + 2 ≤ ((cntK name fn z) : Int) := by omega` is line 126 of the mutant; `omega` at column 54
  (0-based codepoints, the column form of bf-388 and bf-394's omega reds).

## Predictions
| id | prediction |
|---|---|
| VX1 | **`cares_versions_x86` is PROVED** on the three axioms (propext, Classical.choice, Quot.sound): three `have`s and one `exact`; no new lemma, no edit to any existing file. |
| VX2 | The statement is as generated: L2's 14 binders, 100 explicit and 24 implicit, (₁ ∧ ₂) ∧ (₃ ∧ ₄); Item5X86Ev is cmp-equal to the dry run (0 hand edits). |
| VX3 | **Budget:** ≤ 2 builds to green at P2 on committed sources (≤ 3 with the red), inside the price's 2–3 logs; `git diff --name-only --diff-filter=MDR <this pin>..HEAD -- '*.lean' brownfield/tools/` lists 0 files. |
| VX4 | **The red** (audit mode): **ONE error, at :126:54**, `omega could not prove the goal` for `z + 2 ≤ ↑(cntK name fn z)`: the 1.12.0 writer is not proved in the 1.11.0 count's room. 0 errors elsewhere (a failed `have` still supplies its type to the `exact`). |
| VX5 | The census reads both logs under cares_enc stage 4 (one proof build, one red) with no UNCLASSIFIED line added. |

Builds: `PRIO=P2 ./logged-build.sh bf-455 Brownfield.S2B.Item5X86Ev`, then `PRIO=P2 ./logged-build.sh bf-456
attempts/Item5X86EvMutR.lean`.

## What it says, and what it does not
- Off the bug, each version's compiled size function returns its size as a word (cntK, bits 32; z + 2, bits 64), and each
  version's compiled writer, run with an output region of exactly that size, returns the SAME word as the other's, or takes the
  resource exit; each at its own x86 layout and store.
- The room is a HYPOTHESIS tied to the size by statement (hqR₂ names cntK, hqR₄ names (z + 2).toNat), as row 709's L2 theorem
  was: no term runs the size function and passes its return to an allocator. The bytes written stay L2 (`cares_versions`); no
  x86 theorem here carries a region's contents.

## What would show this file wrong
- a premise a conjunct needs that L2's binders do not supply; an x86 parameter or store shared between conjuncts; an axiom beyond
  the three; a hand edit to the generated file; a red elsewhere than :126:54 or more than one error; this file edited after
  Item5X86Ev exists in the tree, except a dated addendum.
