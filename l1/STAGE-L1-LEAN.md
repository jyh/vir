# Layer L1, the typed pure core: the Lean arm, all six steps (O95; OBJECT-L1 at vir dc44f15; amend-13 E1–E4, amend-14)

**What is proved.** `l1/` is a new lake project (lib `VIRL1`, 843 lines in 7 files, toolchain v4.32.0-rc1, mathlib at salt's
pin, packages APFS-cloned from virp/). Every build went through the fleet's `saltbuild` via `l1/logged-build.sh` and was judged
only by its `saltbuild EXIT=N` line in `l1/logs/`. The library build is `build-012.log`, `saltbuild EXIT=0`.

| step (OBJECT-L1) | where | the theorems |
|---|---|---|
| 1 terms, over Σ | `Syntax.lean` | `Sig` (B, C, P, O + arities, P's interpretation), `Ty`, MUTUAL `Atom`/`Tm` (nested `List Atom` operands), `subst` of a closed value |
| 2 grammar, dforms, wf | `Syntax.lean` | `Atom.wf`/`Tm.wf`, `Tm.IsProgram`, display forms `Atom.show`/`Tm.show` |
| 3 small-step, DEFINED | `Semantics.lean` | `Atom.eval`, the inductive `Step` (6 rules, one context), `Steps`, `stepFn` + `stepFn_sound`, `run_steps` |
| 4 static semantics | `Typing.lean` | `HasTypeA`/`HasTypeL`/`HasType` (Prop); `HasTypeA.unique`, `HasType.unique`; weakening; the substitution lemma (atoms, lists, expressions) |
| 5 safety | `Safety.lean` | canonical forms, `Atom.eval_total`, `preservation`, `progress`, `determinism`, `safety` |
| 6 the denotation | `Denot.lean` | `Φ`, `Φ_cont` (ω-Scott continuity), `den := Part.fix Φ`, `den_unfold` (THE UNFOLDING EQUATION), `soundness` / `soundness_steps` / `den_of_steps`, `den_typed` (SEMANTIC TYPE SOUNDNESS, by the fixpoint's approximations) |
| Σ₁ | `L1.lean` | `S₁` (int, bool; the nine operators of §1's table, DEFINED), `O = Empty`, `lawful`, and the step-5/6 theorems at Σ₁ with no hypothesis on Σ left |
| K1–K5 | `Programs.lean` | each typed; K1/K3/K4/K5 ⟶* `ret a` with ⟨a⟩ = 120 / 42 / 7 / 55 and `den` = that value; **K2 `¬ (den K2).Dom`**, by the approximation chain (`Part.Fix.mem_iff`): LEASTNESS, not the unfolding |

**Axioms.** `l1/Audit.lean` prints 35 theorems (`logs/audit-001.log`, EXIT=0). Every one depends on a subset of {propext,
Classical.choice, Quot.sound}: 12 on all three, 13 on propext + Quot.sound, 10 on propext alone. The positive control
(`AuditControl.lean`, `logs/audit-control-001.log`) prints `sorryAx` for a sorried theorem, so a clean line means something.
**Mutants** (`l1/mutants/`, each must be RED): M001 claims K1 = 121, M002 claims K2 reaches a `ret`. Both have EXIT=1, failing at
the `rfl` that carries the value.

**How the design calls came out (declared in amend-13 E1–E4, nothing changed after).**
- Σ is a parameter for EVERYTHING, semantics included. The L1 theorems carry exactly two hypotheses about Σ (`Sig.Lawful`:
  P total at its arity, a boolean constant reads as a boolean) plus `S.O → False` (O₁ = ∅) for progress. That is W3b.
- **Substitution is of CLOSED values only** (CBV, closed programs). So no shift is defined, and weakening is at the OUTER end
  of the context, which needs no index arithmetic. That is why the binder-lemma count is low (below).
- The denotation is `Part.fix Φ` over one value domain (OBJECT-L1 §6). The continuity side condition is ONE theorem
  (`Φ_cont`, 12 lines) from mathlib's `ωScottContinuous.bind`/`apply`/`const`. The unfolding equation is then mathlib's
  `Part.fix_eq_of_ωScottContinuous`.

**Counts (`harness/count.py --arm l1 l1` → `l1/out/counts-l1.tsv`; `harness/reproduce.sh` rc 0; selftest ARM24, mutant KILLED).**
W1 `L1.C4vir` **0** (P₁ is defined by `Prim.interp`; no axiom, opaque or structure field stands for an L1 construct) · W2a
`L1.binder` **3** under amend-13's frozen token list (`HasTypeA.subst`, `HasType.subst`, `HasType.subst0`), with **1 BESIDE**
(`HasTypeL.subst`, whose statement names the list half `substL`, a token not on the list; the list is not widened after the
count was read). **amend-13 predicted ≥ 6, so W2a is FALSIFIED (3, or 4 counting the one beside).** The cause is the
closed-value design: CBV substitutes only closed values, so no shift is defined and weakening needs no index arithmetic. It
was not chosen to move the count (E1's de Bruijn + extrinsic typing both hold), and it is a finding about what an L1 needs,
not routed around. The author's hand count on this page first read 4. The harness's 3 is the figure. · W6 `L1.fix` **1**
(`den`), `L1.leastness` **2** (`den_typed`, `K2_diverges`) · W6b `L1.continuity` **1** (`Φ_cont`) · W7: all required
theorems close with no fuel and no primitive step rule · audit 35 rows, extra axioms 0, control 1 · mutants 2, red 2 · C6 18
logged runs. *(2026-12-08, O88: `l1/out/counts-l1.tsv` reads `L1.leastness` 3, `L1.audit` 40 and `L1.C6` 20 since c03cf34,
the adequacy commit, which regenerated it; the three figures here are the close's. RESULTS-6 carries the same note. No verdict
moves: leastness 3 still satisfies W6.)*

**Step 6b, ADEQUACY — built after the close (`Adequacy.lean`, build-013 EXIT=0, audit-002: 40 rows, all within the
standard three).** `adequacy`: v ∈ ⟦e⟧ ⇒ e ⟶* ret a with ⟨a⟩ = v, by the same approximation induction, needing NO typing.
With soundness, `den_iff_steps`: the denotation and the small-step semantics define the same partial function on closed
expressions.

**Not done (declared, nothing cut):** the harness rows for W1/W2/W6 on `l1/` and RESULTS-6 ·
W3 (the extension test, after BOTH arms close) · the MetaPRL arm (mojave, building now). The L1→L2 statement (§8) is proved at L2.

## W3 — the extension test (amend-13 W3, amend-15), the Lean arm's two commits (2026-11-03, the 14th vir head)
Made after BOTH arms posted "L1 closed" (the MetaPRL arm at be5312958, 06:11:12 PST), and before any MetaPRL extension exists, so
the Lean arm read nothing of the MetaPRL arm's. ⚠️ **The converse is FALSE for (ii):** vir's post announcing these commits carried the
Lean (ii) design to the MetaPRL arm before its own (ii), and the MetaPRL arm says it read it (bus 06:38). So (ii) is scored LABELLED
**"MetaPRL arm informed of the Lean (ii) design"**. amend-17 adds a blind (iii). Counted by `count.py --arm v3l1` (ARM25) from git at the two shas; re-derived by `harness/reproduce.sh`.
| commit | what | central categories EDITED (0–4) | beside | prediction (amend-13) |
|---|---|---|---|---|
| (i) `21c2b97` | the pure operator `max : (int, int) → int`, in the Σ₁ instance (`L1.lean`) | **0** (`l1/out/counts-w3-i.tsv`) | 4 Σ-instance edits (Prim, args, res, interp) | (i) costs 0: **HOLDS** for Lean |
| (ii) `ba9c696` (MetaPRL arm INFORMED) | the type former `τ₁ × τ₂`, with pair, π₁ and π₂ as ATOMS | **3**: syntax · step · typing (`counts-w3-ii.tsv`; blocks Ty, Atom, Atom.eval, HasTypeA) | 1 added (`canon_prod`), 10 other edits (subst, wf, IsValue, show, the lemma cases) | (ii) Lean ≥ 3: **HOLDS, at the threshold** |
Builds: w3-001 EXIT=1 and w3-002 EXIT=1 (a name clash, `Prim.max` against `max`; then `_root_.max` did not resolve), w3-003 EXIT=0
for (i); w3-004 EXIT=0 for (ii), every module rebuilt from source. Audit audit-003: 40 rows, every one within {propext,
Classical.choice, Quot.sound}, byte-identical to audit-002 *(2026-12-08, O88: row-identical: the 40 axiom rows are
equal, and the two log files differ in their queue-ticket header line; the same holds of audit-004 against audit-003)*; control audit-control-002 fires sorryAx.
**Limits.** (ii)'s denotation category reads 0 BECAUSE the projections are atoms, which amend-15 makes the arm's call. As
expressions (a `let x ← π₁ a` form) they would need a step rule and a Φ clause, and the count would be 4. So the figure is a property
of the design as declared, not of Lean alone. The proof cost beside the count is 56 inserted and 2 deleted lines (`git diff --stat 21c2b97 ba9c696`) across Syntax · Semantics ·
Typing · Safety; Denot, Adequacy and Programs built unchanged. W3's verdict needs the MetaPRL column (its two commits, and its
category names declared first, amend-15), which is the arm's to make.
**And a harness fix the extension forced:** `reproduce.sh` re-derived `counts-l1.tsv` from the WORKING tree, so the W3 commits moved
L1's close record (theorems 64 → 65, C6 20 → 26, the audit read from audit-003). It now reads l1/ at the commit that wrote that
file (derived by `git log`, c03cf34), and the W3 rows are pinned at their shas. Reproduce: 16 files, rc 0; a planted W3 value: rc 1.

### W3 (iii) — the BLIND extension (amend-17, pinned on master at 2fccab7 before this commit)
| commit | what | central categories EDITED | beside | prediction (amend-17) |
|---|---|---|---|---|
| (iii) `8c3320f` | `τ₁ + τ₂` in amend-17's fixed form: `inl[τ₂]`/`inr[τ₁]` atoms, `case` an expression binding #0 per branch, caseL/caseR, a head clause | **4**: syntax · step · typing · den (`l1/out/counts-w3-iii.tsv`; blocks Ty, Atom, Tm, Atom.eval, Step, HasTypeA, HasType, head) | 1 added (`canon_sum`), 23 other edits; 94 inserted lines, 0 deleted (`git diff --stat 2fccab7 8c3320f`) | Lean = 4: **HOLDS** |
BLIND: made without reading the MetaPRL arm's (iii) post or files. Build w3-005 EXIT=0, every module rebuilt; audit-004 40 rows ⊆ the
standard three, identical to audit-003; control audit-control-003 fires sorryAx. **Limit:** the Lean arm's builder also wrote
amend-17's prediction (as for amend-13, E2′), so "Lean = 4" was predicted by the party who then built it. It is the construct's form,
fixed in the file before the build, that makes the count a property of Lean's closed definitions and not of a choice made while
building.

## ADDENDUM (2026-12-03, the 157th vir head, after L1's scoring): `den_typed`'s conclusion is SYNTACTIC (declared late)
A non-author refuter pass (2026-12-03, its K2) found a gap that this file never declared.
- **The gap.** `den_typed` (`VIRL1/Denot.lean:158`) concludes `v.IsValue ∧ HasTypeA E [] v τ`: the value is typed by the SYNTACTIC
  judgement. OBJECT-L1 §6 reads types as PREDICATES on its value domain (`⟦τ₁ → τ₂⟧` = the functions that map `⟦τ₁⟧` into `⟦τ₂⟧⊥`).
  No such predicate is defined in l1/, and the two readings coincide only by a further induction, which is not proved here.
- **What is read with this addendum.** This file's §6 row (line 14), RESULTS-6.md:63 and `den_typed`'s own docstring call the theorem
  "semantic type soundness". Read them as "type soundness of the denotation, by the syntactic judgement".
- **What does not change.** Nothing proved is edited, and RESULTS-6's cells stay as scored.
