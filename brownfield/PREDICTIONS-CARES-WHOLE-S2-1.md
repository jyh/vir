# PREDICTIONS-CARES-WHOLE-S2-1 — STATUS-vir row 792 S2-1: the whole's two inner label loops, ported from the hardened writer by a generator (pinned before its build)

Written 2026-12-06 by the 186th vir head on local branch `brownfield-layer`. **Pinned BEFORE any build of these objects.** The
objects are committed with this file. S2 was priced at 2–6 logs (PRICE-CARES-WHOLE-0B §2); S2-1 is its first part.

## What was measured before the pin (no Lean): S2 splits in two
A census, by a scratch script, of the hardened writer's value files (GreenCaresFixedCvJV1/V2), per declaration, counting lines that name
each edit class a port to the whole would touch:

| decl | lines | the writer's post (`retC`, `put q0 Out fq`) | exit lemmas called | `t ≤ m` | room | tuple positions |
|---|---|---|---|---|---|---|
| c8V (count loop) | 95 | 0 | 0 | 0 | 0 | 0 |
| c19V (copy loop) | 103 | 0 | 0 | 0 | 2 | 0 |
| o4V (outer loop) | 123 | 3 + 3 | v28, v30, v6 | 1 | 3 | 0 |
| v16 | 20 | 2 + 2 | v17 | 0 | 0 | 0 |
| v0V, the claim | 74, 16 | 2, 1 | 0 | 0 | 3, 3 | 0 |

- **The inner loops are continuation-passing already** (premises H16, H27). They name neither the writer's post nor its exits,
  so they port by renames. **S2-1 is those two.**
- **o4V and v16 tie the loop to the writer's own return.** The whole's final value is decided later, at b46–b54, by S3's
  blocks. S2-2 restates them with an abstract post and continuation-passing exits; that is a design act of its own, not a rename.
- 0B's second risk, tactic text that names tuple positions (`.fst`/`.snd`), measures **0** in both files.
- **The header shift.** The writer's q starts at offset 0 of its buffer. The whole's q starts at **K = 12**, the constant of
  `x.q + K` in the whole's b18 (`q += HFIXEDSZ`), read from T. The writer's lemmas are generic in the written prefix `P`/`W`
  (`|W| = t`, `W ++ enc(rest) = Wf`), so the header bytes can simply BE the prefix's first 12. Only two kinds of bound change:
  - `t ≤ p + 1` becomes `t ≤ p + 1 + 12`;
  - the room `z + 2 ≤ Lq` becomes `z + 2 + 12 ≤ Lc`.

## The objects
- **`tools/mk_cares_whole_s2.py`**, the generator. It reads both terms through cut_planner.EXTRA (each refused unless T regenerates
  it) and derives:
  - the tag offset +15: the writer's labels 4..29 equal the whole's 19..44 once trailing digits are stripped;
  - K = 12;
  - the slot map, from cares_whole_s2a.slot_map;
  - the 13 frame slots, as section variables `f_…`, typed from GreenCaresWholeJ's generated `sW`.
  - It cuts c8V and c19V from GreenCaresFixedCvJV1.lean and applies these counted edits:

    | edit | count |
    |---|---|
    | `TFjV name q0 Ln Lq fn v0 hU N` → `TWl <prefix> (N+15)` | 6 |
    | `unfold TFjV` → `unfold TWl TWV` | 4 |
    | `goFj N` → `goWj (N+15)` | 18 |
    | `vrunVJ FatFj_subst` → `vrunVW FatWj_subst` | 18 |
    | `jFj` → `jWj` | 12 |
    | `put(_snoc) q0` → `put(_snoc) call` | 5 |
    | `(Lq : Int)` → `(Lc : Int)` | 2 |
    | K, in `t ≤ p + 1` | 3 |
    | K, in the room | 1 |
    | the names c8V/c19V → c23W/c34W | 2 |
    | `q0` → `call` in prose | 2 |

  - It refuses any residual writer token (q0, Lq, TFjV, goFj, jFj, FatFj, vrunVJ, hU) in the output.
- **`Brownfield/GreenCaresWholeJV1.lean`** (generated) holds `TWl` (TWV with the writer's seven state arguments placed by the map;
  the frame and the two cells pass through), `c23W` and `c34W`, and two `#print axioms` lines.
- **`Brownfield/GreenCaresWholeJV1Red.lean`** (generated, `--red`) holds three mutant ports, each in its own namespace:
  - **Q**: `TWlQ` exchanges the whole's q and name.addr slots;
  - **L**: `TWlL` exchanges len and buflen;
  - **T**: every `goWj` at +14, while the statements stay at +15.
- `open_census.py` on the dry outputs: 0 findings.

## Predictions
| id | prediction |
|---|---|
| WS21-1 | Both generated files equal a fresh regeneration by the committed generator into an empty directory (`cmp` 0 each). |
| WS21-2 | bf-703, `PRIO=P2 ./logged-build.sh bf-703 Brownfield.GreenCaresWholeJV1`, is green: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`. `c23W` and `c34W` each print axioms within {propext, Classical.choice, Quot.sound}, with no `sorryAx`. No `set_option` was added. |
| WS21-3 | **Its risk, named in advance.** The whole's state has 24 slots against the writer's 9, and c19V steps eight blocks inside ONE declaration. If WS21-2 fails, it fails as a RESOURCE limit (a heartbeat timeout or maxRecDepth) inside `c34W` or `c23W`, never as a false step. Per the heartbeats card, the fix is a cut (one block per lemma), never a raised limit. |
| WS21-4 | **The red file.** bf-704, `PRIO=P2 ./logged-build.sh bf-704 Brownfield.GreenCaresWholeJV1Red`, ends with `saltbuild EXIT≠0`. These four carry ≥ 1 error each: `c34W_Q` (the copy loop writes q), `c23W_L` (the count loop writes len), `c23W_T` and `c34W_T` (the tag check). These two carry 0 errors: `c23W_Q` (the count loop writes neither q nor name.addr) and `c34W_L` (the copy loop writes neither len nor buflen). Each of `c23W_T` and `c34W_T` has exactly ONE error, at its first `refine goWj` line. |
| WS21-5 | 2 logs (bf-703, bf-704), inside S2's priced 2–6 for the whole of S2. |
| WS21-6 | At scoring, `git diff --name-only --diff-filter=MDR <pin>^..<last object commit>` lists 0 files, the pin commit adding files only. The range ends at the last OBJECT commit, never HEAD: the S1 card's fourth form. |

## What would show the design wrong
- A K edit that is not enough, such as an omega obligation that needs `t` and `m` at the writer's offsets. The fix then is in
  the edit list, and the list is reported.
- `c23W_Q` or `c34W_L` red. Then a loop reads a slot its writer lemma treats as pass-through, and S2a's frame is wrong for that
  slot.
