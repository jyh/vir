# PREDICTIONS — STATUS-vir row 722, stage 0b: c-ares' size value port onto its `--cap-var` term, closed by its one cap

Pinned 2026-12-04 by the 169th vir head on local branch `brownfield-layer`. It is pinned BEFORE the Lean file below exists in the
tree and before any build for it. Stage 0a (RESULTS-CARES-SIZE-CV0) produced the term (TL_cares_size_fixed_mcv.lean: 4 blocks,
NO parameters, Γ₀ = [CAP_name]) and its probe (CaresSizeCvProbe.lean, which defines `eZv`). This is row 588 stage 0b's move
(PREDICTIONS-ADLER-CV, one cap) applied to row 709 S6a's one proof file: GreenCaresSizeV, namespace `Brownfield.CZ`, the value of
c-ares 1.12.0's `cares_size_fixed` (`strlen(name) + 2`) over T's `--movechk` term.

## The object
- **tools/mk_cares_size_cv.py** writes GreenCaresSizeCvV (namespace `Brownfield.ZV`, beside the probe's `eZv`) from GreenCaresSizeV
  through tools/cv_port.py. Nothing is typed into a proof:
  - an item is CARRIED iff its code names T's term or a carried item (the fixpoint);
  - every other declaration is the source's own, opened from `Brownfield.CZ` by name;
  - carried text gets exactly 13 named renames (tl_cares_size_fixed_mc_body→…_mcv_body, DlZ→DlZv, FatZ→FatZv,
    FatZ_subst→FatZv_subst, cz_chain→zv_chain, cz_default→zv_default, TZ→TZv, goZ→goZv, goRZ→goRZv, jZ→jZv, eSize→eZv',
    eSize_eq→eZv'_eq, cares_size_value→cares_size_cv_value);
  - 2 carried block lemmas keep their names (z3, z1);
  - two entry items are REPLACED. The closed instance is `eZv' name := (eZv).subst 0 (.const (.cap name) : Atom₂)`; Γ₀'s order
    is read from the term's header. `eZv'_eq`'s right-hand side is tools/splice_entry_cv.py's stdout, taken whole.
  - **The default is NOT replaced:** block 3 (`return n + 2`) holds no memory op, and it is byte-identical in the two terms (read
    by a scratch block splitter: blocks 0, 2 and the default SAME; block 1 differs by ONE inserted `.letE`, after the toIntS step
    and before the load). So `dRetZ` is the source's own, opened by name, and `zv_default` closes against it.
- **This is the first term with NO parameters.** Two tools needed one change each (committed with this pin):
  - **tools/splice_entry.py** read an entry only as `def NAME (…) : Code :=`; T prints a parameterless entry `def NAME  : Code :=`.
    The parameter list is now optional (two exclusive alternatives: the character after `def NAME ` is `(` or a space).
    Red first: at 20ec508 it REFUSED this entry ("no entry def for tl_cares_size_fixed_mcv", rc 2); now it prints the entry.
  - **tools/cv_port.py** refused any top-level `open` after the body's leading opens; GreenCaresSizeV opens SR and CR above its
    closed control (SZ6). Such a line is now carried iff a carried item after it in the same file names one of its names, and a
    `/-!` header over it follows it; any other `open` shape there is refused. Red first: at 20ec508 cv_port REFUSED the source
    ("unknown top-level shape 'open Brownfield.SR (byteF)'", rc 2).
  - **Without such inputs nothing changes:** `--check` on the five existing wrappers reads **16 of 16 IDENTICAL** before and after
    both changes (strlcpy 4, D6 3, m2 3, adler 5, p1 1).
  - Arms in a scratch mirror (symlinked tools, a mutated source; nothing in the tree written): `open Brownfield.SR` (no list)
    REFUSED rc 2; `open Brownfield.SR (byteF) in` REFUSED rc 2; the SZ6 claim example removed: rc 0 with both opens DROPPED and
    the SZ6 header with them (carried 15); the unmutated mirror: rc 0, both opens carried.
- **The claim:** `Brownfield.ZV.cares_size_cv_value` is row 709's `cares_size_value` statement with `eSize name` read as
  `eZv' name`.
- **Carried verbatim, disclosed:** the claim's docstring still says "over T's `--movechk` term" (the source's text; the generated
  header states the retarget). Earlier ports carry the same sentence (GreenStrlcpyCvV2, GreenUnescD6Cv, GreenUnescD6P1CvV).

## Measured before this pin (the generator and the splice; no Lean; the output dumped to scratch only)
- **Dry run:** one file of 135 lines; 16 items carried (14 named and 2 `example`s: the chain's length and SZ6's closed control);
  4 not carried, 3 of them opened by name (PostZ dRetZ sZ) and SZ6's `LpC` example dropped (it names no carried item). Every
  rename fired: tl_cares_size_fixed_mc_body 7, DlZ 2, FatZ 13, FatZ_subst 6, cz_chain 3, cz_default 2, TZ 5, goZ 4, goRZ 2,
  jZ 4, eSize 1, eSize_eq 1, cares_size_value 2. Mid-body opens: 2, both carried. `#print axioms` lines: 3 (eZv'_eq, z1, the
  value). No `sorry`.
- **The spliced entry** equals GreenCaresSizeV's `eSize_eq` right-hand side after ONE normalisation, FatZ→FatZv: the state's cap
  slot reads `(.const (.cap name))`, sZ's slot.
- **Sites in the output** (line:column, columns from 0, derived by a script from the dry text; the written file must equal it,
  `--check`): eZv''s definition is :101; `set_option maxRecDepth 200000 in` is :103 and eZv'_eq's DOCSTRING opens at :104 (the
  measured rule: the declaration-level error of a false `:= rfl` under `set_option … in` sits on the docstring's first line;
  bf-273, bf-277, bf-287, bf-402); its `rfl` is at :107:150; the value's `exact jZv (z1 …) rfl rfl` is :117, four `rfl`s on the
  line, the LAST (jZ's `ha'`) at :117:87.

## Predictions
| id | prediction | how it is read |
|---|---|---|
| CV1 | **The dispatcher keeps its shape.** `zv_chain` and the length `example` (3 tested blocks) close by `rfl`; `zv_default` closes by `rfl` against the source's `dRetZ`. | the build |
| CV2 | **The closed instance folds.** `eZv'_eq` closes by `rfl` on `[propext]` at most (eAv'_eq, eUp'_eq: `[propext]`). | the build; `#print axioms` |
| CV3 | **GREEN with the SAME tactic text.** One build of target `Brownfield.GreenCaresSizeCvV`: `saltbuild EXIT=0`, 0 errors in both orders, no `sorry`. `cares_size_cv_value` and `z1` are within `[propext, Classical.choice, Quot.sound]`. SZ6's closed control elaborates (name = 0). **0 library lines, 0 new stepper rules, 0 edits** to the source, TL_cares_size_fixed_mc(v) and the steppers. vrunV's `letRet_rule` takes block 1's inserted letE with z1's text unchanged. | EXIT; errors; axioms; `git diff --name-only --diff-filter=MDR <this pin>..HEAD -- '*.lean' tools/` lists 0 files |
| CV4 | **Budget.** ≤ 2 builds to green (≤ 4 counting the two pinned reds), each `ticket P2` on committed sources. **0 hand edits to a generated file**: a defect is fixed in the generator and the file regenerated. The port module builds within 6× its source module's time (GreenCaresSizeV: 1.2 s at bf-385, so ≤ 7.2 s). | the logs; `git log` on the file; `--check` |
| CV5 | **MA, the cap's binding is seen** (attempts/CaresSizeCvMutA.lean = GreenCaresSizeCvV.lean with eZv''s definition substituting `.cap (name + 1)`; one line, :101; audit mode): **RED, TWO errors, both on `eZv'_eq`**: the declaration-level "Not a definitional equality" at **:104:0** (the docstring line) and the `rfl` term's mismatch at **:107:150**. 0 errors in cares_size_cv_value, which elaborates against eZv'_eq's stated type. | the log's error lines |
| CV6 | **MB, the binding is load-bearing** (MA plus the spliced right-hand side's cap slot changed to `.cap (name + 1)` to agree; two lines, :101 and :107): **eZv'_eq is green**, and there is **ONE error, at :117:87**, the last `rfl` of `exact jZv (z1 …) rfl rfl` (jZ's `ha'`). The entry's state then carries cap `name + 1` where `sZ 1 n name` carries `name`. z3 and z1, generic in name, have 0 errors. | the log's error lines |

Builds, in order, each on committed sources:
`PRIO=P2 ./logged-build.sh bf-413 Brownfield.GreenCaresSizeCvV`, then `PRIO=P2 ./logged-build.sh bf-414 attempts/CaresSizeCvMutA.lean`
and `PRIO=P2 ./logged-build.sh bf-415 attempts/CaresSizeCvMutB.lean`.

## Not in this stage
Stages 1–4 for cares_size_fixed (TYPED, STATICS, SRC, X86; a store-free term), then cares_count, then cares_encode_fixed with a
re-price gate after its stage 3 (PRICE-CARES-ITEM5-X86's order), each pinned first.

## What would show this file wrong
- a library, source or stepper edit;
- an axiom beyond the three;
- a hand edit to the generated file;
- a red whose site is not the one pinned;
- any of the five existing wrappers' `--check` reading less than all identical after the engine changes;
- this file edited after the Lean file exists.
