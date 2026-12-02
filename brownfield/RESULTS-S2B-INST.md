# STATUS-vir row 575, stage 4: crc32_z's S2B INSTANCE — results against PREDICTIONS-S2B-INST (c675e35)

Written 2026-12-02 by the 128th vir head on local branch `brownfield-layer`. InstCv.lean was committed (fc914f1) before its first
build.

**`Brownfield.S2BI.crc32_cv_compiled` is PROVED** (receipt bf-244, `saltbuild EXIT=0`):
- 0 errors in both orders, 0 `sorry`, and its axioms are `[propext, Classical.choice, Quot.sound]`.
- On a store σ ⊎ σf whose part σ holds the buffer and the table: every terminating source run of crc32_z's typed cap-var term
  is matched by a compiled run whose result words are VRel-related to crc32_z's value, `crc32Val crc fb b len`.
- It composes stage 1's `cv_compile_noovf`, stages 2–3's `cv_srcInRange_typed` and row 572's `cv_value_typed`.

## Scored
| id | measured | verdict |
|---|---|---|
| SI1 | GREEN at its FIRST build (bf-244) against ≤ 3. It is **41 lines** (`wc -l`) against ≤ 45. The axioms are the three. | **HOLDS** |
| SI2 | The proof (lines 29–34) cites exactly `cv_compile_noovf`, `Brownfield.S2BS.cv_srcInRange_typed` and `cv_value_typed`, and reads `Placed` once (`hpl b Lb hb`). hB takes ONE `omega`. No lemma and no ⟶₂ step about crc32 is added. | **HOLDS** |
| SI3 | bf-244's `#check` of `cv_compile_noovf` and of `crc32_cv_compiled`, in the same build, differ in exactly two places: `σ` → `σ ⊎ σf` (the run's store, twice), and `VIRC.valOf w` → `VIRC.valOf (VIRL1.Atom.const (VIRL2.Const.bits VIRL2.Width.w64 (Brownfield.CRS.crc32Val crc fb b (BitVec.ofInt 64 len).toNat)))`. That is the value `cv_value_typed`'s first conjunct equates `valOf w` with. | **HOLDS** |
| SI4 | Run as bf-245, after the pin (ff2679f): `saltbuild EXIT=1`, with **3** error lines (0 in the other order):<br>• **30**: `omega could not prove the goal`, as predicted;<br>• **33**: `Unknown identifier hlen`, as predicted;<br>• **28:102**: `unsolved goals`, at the proof's own `by`. NOT predicted.<br>The third is not a third use of `hlen`. Line 33's `rw` is in the MAIN tactic block, so its failure aborts the block, and Lean reports the goal left open at `by`. (SB4's failing `rw` sat in a nested `have … := by`, which recovers as a unit, so it had no such line.) `hlen`'s two uses are exactly the two predicted. | **FALSE** (one unpredicted line: the abort's `unsolved goals`) |

## SI4 — the mutant, PINNED here after bf-244's green and BEFORE its run
- **The mutant:** attempts/InstCvMutSI4.lean is InstCv.lean in namespace S2BIM4, with `(hlen : (BitVec.ofInt 64 len).toNat ≤ Lb)`
  removed from line 18. No line is added or removed, so the line numbers are the green file's.
- **Predicted:** RED with errors on exactly TWO lines:
  - **30**: hB's `omega`, which cannot bound the length word without `hlen`;
  - **33**: `cv_value_typed`'s `hlen` argument, an unknown identifier.
  Nothing else errors: not the statement, not `cv_compile_noovf`'s call on line 31, and not the final `exact`.
- **WRONG IF** any other line errors, or either of the two is clean.

## Limits
- The hypotheses are over the WHOLE store σ ⊎ σf: `WF`, `Placed`, `CellsInR`, and the two lookups beside the RegionAt facts on
  σ. Deriving the lookups from RegionAt is not done.
- `Placed` is LoaderB's 2⁶⁰ layout bound, the x86 placement's assumption. It is not derived.
- VRel at a word type says the compiled words ENCODE the value. Reading the 64-bit word out at the x86 edge is row 576 (S3).
