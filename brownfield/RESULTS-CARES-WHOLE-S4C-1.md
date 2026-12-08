# RESULTS-CARES-WHOLE-S4C-1 — STATUS-vir row 792 S4c-1: the whole against CWS.query (max_udp_size = 0), proved and scored

Written 2026-12-06 by the 188th vir head on local branch `brownfield-layer`. Predictions: PREDICTIONS-CARES-WHOLE-S4C-1, pinned at
f945c67 before any build of its objects, with ADDENDUM 1 (a22987f) after the green and before the red. Three object logs:
bf-761 (EXIT=1), bf-762 (EXIT=0) and bf-763 (EXIT=1, the red as re-pinned).

## Verdict: 3 HOLD, 1 FALSE (WS4C1-1 as pinned)
**`queryW0` is proved: the WHOLE of c-ares ares_create_query 1.12.0, over its hardened term, against `CWS.query`, for
max_udp_size = 0.**
- From the entry, with any initial state, a name whose NUL is at z (z < 2^31, NoZ before it) and a heap region of the C's own
  size z + 18, no reachable configuration faults, and EVERY return reached yields `BitVec.ofInt 32` of query's code. *(2026-12-08, O111, a non-author read of CARES-WHOLE-SUMMARY's same sentence: `queryW0` also carries `hzL : z < Ln` and `hbyte`, every name cell 0..255, the one premise the hardening adds; RESULTS-CARES-WHOLE-S4C-2 lists both; written on this line so no line of a chain file moves.)*
- *bufp then holds query's tag, and *buflenp its length.
- The heap holds query's buffer. When the name does not encode, it holds the header and the writer's partial output.
- (Corrected by the same head, before any push: this line first said "the function returns". `Triple`, in
  l2/VIRL2/Logic.lean, is fault-freedom plus partial correctness, so termination is not stated. CARES-WHOLE-SUMMARY says the
  same.)
- All three outcomes are covered: the name fails to encode (8), the buffer is longer than 271 (8), and success (0).

| id | verdict | the measurement |
|---|---|---|
| WS4C1-1 | **FALSE as pinned** | bf-761: `saltbuild EXIT=1` with exactly 2 errors, both `omega could not prove the goal` (:238, :247). `rw [hu0]` had also rewritten `s_max_udp_size.toNat` inside `qbytes …`'s own argument, so the two lengths were different omega atoms. With the fix `rw [if_pos hu0]`, bf-762 is green: `saltbuild EXIT=0`, 0 errors, 0 `sorry`, 0 timeout lines, and all 13 theorems print axioms within the standard three (`queryW0`: [propext, Classical.choice, Quot.sound]). |
| WS4C1-2′ | **HOLDS** | bf-763: `saltbuild EXIT=1` with exactly 3 errors, each ``Tactic `rfl` failed``, at :65:18 (Hfail), :98:22 (53) and :110:44 (54/55). There are 0 timeout lines. The Hfail error reads `Function.update gB (bufp + 0) (↑(8, 0, 0, []).2.2.1 + 1)` against `Function.update gB (bufp + 0) 0`. This replaces WS4C1-2, as that prediction's own text provided. |
| WS4C1-3 | **HOLDS** | 3 object logs, inside 2–6. |
| WS4C1-4 | **HOLDS** | `git diff --name-only --diff-filter=MDR f945c67^..a22987f` lists nothing. The range adds five files (the stage's three and two logs) and modifies none that existed before. |

## What the method bought
- **The skeleton probe made the composite cheap.** Probe 15 checked only that the chain of explicit positional `refine`s
  unifies, with every side condition `sorry`.
  - The pinned composite then failed on one arithmetic slip, at two sites.
  - The 30-odd side conditions, the three terminals' twelve post equations, and the spec's header, buffer and length were all
    right at the first build.
- **The argument-count script found three refines one short before the pin** (`w55E` twice, `w53E`). Neither of those had been
  in the probe.

## Owed
- **S4c-2:**
  - the max_udp_size ≠ 0 branch: endW's H47 → opt47W → optW → w52nX → 53 / w54X → 55, with the OPT record against qbytes'
    tail and the bound 282;
  - the final theorem over both branches, by cases on max_udp_size with Lc = z + 18 + (11 if ≠ 0);
  - a closed WITNESS that `queryW0`'s and the final theorem's hypotheses are satisfiable.
