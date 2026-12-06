# PREDICTIONS-CARES-WHOLE-S1 — STATUS-vir row 792 S1: the whole function's VALUE skeleton over its hardened term, with four regions (pinned before its build)

Written 2026-12-06 by the 186th vir head on local branch `brownfield-layer`. **Pinned BEFORE any build of these objects.** The
objects are committed with this file. S1 was priced at 1–3 logs (PRICE-CARES-WHOLE-0B §2).

## Two design facts measured before the pin (they change ADDENDUM 2's S1 design)
1. **S1 owes the VALUE skeleton only, so no `post_ex3`.** ADDENDUM 2 planned a `post_ex3` for a return lemma into a post with
   three region existentials: d32's safety shape. But the template's VALUE files use none of GreenCaresSafe's safety lemmas.
   - Counted over GreenCaresV1/V2/VT: d0, d4, d6, d16, d17, d27, d28, d30, d31, d32: 0 lines naming each. d8 and d19: 1 line each, both in
     V1's docstring (line 5).
   - The lines that do name a Safe declaration name its infrastructure: `FatC_subst` 59, `goC` 58, `jC` 45, `TC` 1 (a docstring), `sC` 1,
     `dRetC` 1, `goRC` 1, `eCaresFixed`/`_eq` 2 each.
   - So the whole's per-block triple `TWV` follows `TFjV`: an EXACT post (`PostW`: the result, name's fn, and the heap's and the
     two cells' contents). Its return lemma closes with `⟨rfl, h⟩`, as `v32` does. S4 weakens the exact post to `query`'s form.
2. **Four regions need new STEPPER rules, not only a new lemma.** Green.lean:63–86's `ldL` steps the first region of
   `RegionAt p n f ∗ R`. `ldR` and `stR` step the right side of a TOP-LEVEL `∗`, which must itself be a `RegionAt`.
   - `∗` is infixr, so in `name ∗ (call ∗ (bufp ∗ buflenp))` the top-level right side is a `∗`.
   - So every store (into the heap or either cell) and every heap load matches no rule, and `vrunVJ` stops.
   - `Brownfield/S2B/StepW.lean` (hand-written, generic, names no program) adds:
     - `ldF`/`stF`: the first region, reached through two assertion maps;
     - `ldM`/`stM`: the second region;
     - `st3`: the third;
     - `st4`: the last of four;
     - `vstepVW`/`vrunVW` = `vstepVJ`, then those four.
   - Only shapes a smoke lemma exercises are included. The whole's term never loads from a cell: each cell is written by b0 and
     b54 only.

## The objects
- **`Brownfield/S2B/StepW.lean`**, the rules above. It imports `VIRL2.OwnAll` for `sep_swap` and `sep_mono`, which no
  Brownfield file has used before.
- **`tools/mk_cares_whole_s1.py`**, the generator. It reads cut_planner.EXTRA's `cares_whole_j` and refuses unless T regenerates
  `Brownfield/TL_cares_whole_mcvj.lean` byte for byte (dry run: IDENTICAL, 323,692 B, sha256/12=68019956664c). It derives:
  - the chain: 55 tested blocks, so `splitN 110`;
  - the default `dRetW`, from `tools/splice_default.py` at tag 54. It is `ret retval`, slot 6;
  - `sW`, with 24 binders after the tag. Each binder's kind comes from T's initial tuple and is refused unless it agrees with the
    layout's class:
    - bits32 ×9, bits16 ×2, bits64 ×4;
    - offsets q, name.addr, p (Int);
    - caps name, bufp, buflenp, call;
    - phis 48, 65 (Bool);
  - the regions, ordered name, call (the heap cap, info['heapcap']), bufp, buflenp, and checked against T's cap slots. The two
    cells are one-cell regions, as in the acceptance's contract (`cares_whole_interp.run_term`);
  - the four smoke blocks' shapes, read from T and refused on any difference:
    - b55: `ret retval`;
    - b53: jumps to 55, no memory op;
    - b54: jumps to 55; stores to buflenp, then bufp;
    - b11: jumps to 13; a load from call, then a store to call. Its poison join's probe is excluded.
- **`Brownfield/GreenCaresWholeJ.lean`** (generated). It holds:
  - the skeleton: `DlWj`/`FatWj`, `wj_chain` and the length example by `rfl`, `dRetW`/`wj_default`, `FatWj_subst`, `sW`,
    `PostW`, `TWV`, and `goWj`/`goRWj`/`jWj`;
  - the smoke lemmas, under `vrunVJ` for w55/w53 and `vrunVW` for w54/w11:
    - `w55`: the return, into the exact post;
    - `w53`: retval := 8, then `w55`;
    - `w54`, in CPS: the two cell stores, regions 4 and then 3;
    - `w11`, in CPS: a heap load with its byte fact, the poison join, and a heap store, all in region 2;
  - nine `#print axioms` lines.
- **`Brownfield/GreenCaresWholeJRed.lean`** (generated, the red file). It restates w54 and w11 as:
  - `_J`, under `vrunVJ`;
  - `_noLdM`, `_noStM`, `_noSt3`, `_noSt4`, each under `vrunVW` less one rule;
  - `_green`, under `vrunVW` itself.
- `open_census.py` on the dry outputs and StepW.lean: 0 findings over 3 files.

## Predictions
| id | prediction |
|---|---|
| WS1-1 | The two generated files equal a fresh regeneration by the committed generator into an empty directory (`cmp` 0 each). |
| WS1-2 | bf-700, `PRIO=P2 ./logged-build.sh bf-700 Brownfield.GreenCaresWholeJ`, is green: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`. Each of the nine `#print axioms` lines names only axioms from {propext, Classical.choice, Quot.sound}, and never `sorryAx`. |
| WS1-3 | `wj_chain`, the length example, `wj_default` and `FatWj_subst` elaborate by `rfl` with no `set_option`, as in the template, over a term 5.7× the template's. If this fails, it fails as a RESOURCE limit (maxRecDepth, heartbeats or deep recursion) at those declarations, and it is fixed by an option at the declaration, never by a change of statement. |
| WS1-4 | **The control.** bf-701, `PRIO=P2 ./logged-build.sh bf-701 Brownfield.GreenCaresWholeJRed`, ends with `saltbuild EXIT≠0`. `w54_J` and `w11_J` are red: the two-region stepper steps neither. Each has exactly one error, at its `exact jWj` line. |
| WS1-5 | **The rules, one mutant each, in the same build.** `w11_noLdM`, `w11_noStM`, `w54_noSt3` and `w54_noSt4` are each red, with exactly one error at its `exact jWj` line. `w54_green` and `w11_green` have 0 errors. bf-701 has exactly 6 errors, in exactly those 6 declarations. |
| WS1-6 | 2 logs (bf-700, bf-701), inside S1's priced 1–3. |
| WS1-7 | At scoring, `git diff --name-only --diff-filter=MDR <pin>^..HEAD` lists 0 files. The pin commit adds these five files and modifies nothing. |

## What would show the design wrong
- w11 green under `vrunVJ`. Then the two-region rules reached region 2 after all, and StepW is not needed there.
- A green build that needed a changed statement.
- The byte fact `hb` failing to close the poison join at `call + (s_q + 2)`. Then the stepper's normal form of a heap address is
  not the one S2's generated lemmas will state. That would be a finding for S2, not a defect of S1.
