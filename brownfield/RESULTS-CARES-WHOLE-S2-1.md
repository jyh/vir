# RESULTS-CARES-WHOLE-S2-1 — STATUS-vir row 792 S2-1: the whole's two inner label loops, ported by generator, scored

Written 2026-12-06 by the 186th vir head on local branch `brownfield-layer`. Predictions: PREDICTIONS-CARES-WHOLE-S2-1, pinned at
5f81ade before any build (the pin adds four files and modifies none). Three logs: bf-703 (EXIT=1), bf-704 (EXIT=0), bf-705
(EXIT=1, the red file as predicted).

## Verdict
**The count loop (whole b23) and the copy loop (whole b34) are proved over the whole's hardened term, ported from the hardened
writer's c8V and c19V with the writer's tactic text unchanged.** The port's edits are the generator's counted list (73), with one
named constant: K = 12, the header's size, read from T's b18. bf-704 is green: `c23W` and `c34W` print [propext,
Classical.choice, Quot.sound], built in 7.2 s.
- The red file shows the statements are tied to the whole's term, slot by slot. Exchanging q with name.addr reds the copy loop
  alone. Exchanging len with buflen reds the count loop alone. Each of these swaps leaves the other loop, which passes both
  slots through, green. Shifting `goWj` to +14 reds both loops at their first step.
- **3 of 6 predictions HOLD; 3 are FALSE:**
  - WS21-2, as pinned: one name capture;
  - WS21-3: the failure was a capture, not a resource limit;
  - WS21-5: 3 logs where 2 were predicted.

## Scoring
| id | verdict | the measurement |
|---|---|---|
| WS21-1 | **HOLDS** | The committed generator at HEAD regenerates both files into an empty directory, `cmp` 0 each. The generator as pinned (`git show 5f81ade:…`) regenerates both PINNED objects, `cmp` 0 each. |
| WS21-2 | **FALSE as pinned** | bf-703 ended with `saltbuild EXIT=1` and 2 errors, both in `c23W`; `c34W` was green, with standard axioms.<br>**The cause was a NAME CAPTURE.** The writer's c8V proof binds a local hypothesis `hC` (`intro ln c p b15 hk hp hmp hpz hln hC hR`). Inside the proof it shadowed the port's section variable `hC`, the heap's post contents, so `TWl … hC …` (:60:49) took `c + … = C` where an `ℤ → ℤ` was expected. The second error (:65:18) uses the `have` the first one failed.<br>**The fix is in the generator.** The post contents are renamed `oC oB oL`, an α-renaming of section binders, so no statement changes. The generator now REFUSES any name it adds that the source binds as an identifier; red backwards, restoring `hC` is refused, naming ['hC']. The fix is c9b02cd.<br>bf-704 is then green: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`, standard axioms, no `set_option` added. |
| WS21-3 | **FALSE** | The failure was a capture, not a resource limit. The resource risk named in advance did not occur: the file built in 7.2 s (bf-704) with the 24-slot state, under the default budgets. |
| WS21-4 | **HOLDS** (the red build is bf-705: bf-703 took the id the pin gave it) | `saltbuild EXIT=1`, exactly 4 errors in both orders:<br>· `c34W_Q` (:166, its `exact jWj H` after the store);<br>· `c23W_L` (:281, the jump after len++);<br>· `c23W_T` (:482:39) and `c34W_T` (:579:39), ONE each, at the first `refine goWj`.<br>`c23W_Q` and `c34W_L` carry 0 errors. |
| WS21-5 | **FALSE** | 3 logs (bf-703, bf-704, bf-705) where 2 were predicted. S2 stands at 3 so far, inside its priced 2–6. |
| WS21-6 | **HOLDS** | `git diff --name-only --diff-filter=MDR 5f81ade^..c9b02cd` (c9b02cd is the last object commit) lists 0 files. |

## What S2-2 needs (measured here or in the census)
- **The two inner loops are done as continuations.** `c23W` takes its exit at b31 as the premise H16 (writer's 16). `c34W` takes
  its exit at b42 as the premise H27 (writer's 27). Both are stated over `TWl` with K in the copy loop's bound and room.
- **o4V and v16 remain.** They name the writer's own post, `retC (Out, Ok)` and `put q0 Out fq`, and call its exits:
  - `v6` and `v17`, the bad-name exits (whole b21, b32: retval := 8, then b55, so `w55` at `bv32 8`);
  - `v28` and `v30`, the end of the name (whole b43, b45 → b46).
  - The writer's success output INCLUDES the root `0`, which its v31 writes. In the whole the root `0` is written at b46,
    with the question after it.
  - S2-2 therefore restates o4/v16 with an abstract post and continuation-passing exits:
    - a failure premise giving v0 = `bv32 8` and the heap at that point;
    - the success exit as a premise at b46, with the heap holding the prefix.
  - Its edits are not renames, so it is priced and designed apart.

## Files
- `tools/mk_cares_whole_s2.py`, `Brownfield/GreenCaresWholeJV1.lean`, `Brownfield/GreenCaresWholeJV1Red.lean`;
- logs/bf-703.log, bf-704.log, bf-705.log, with home paths redacted as in earlier logs.
