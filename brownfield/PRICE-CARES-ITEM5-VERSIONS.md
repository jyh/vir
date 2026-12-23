# STATUS-vir row 709 step 6: ITEM 5 for the VERSIONS at L2 (each version in its OWN room, off the bug) — PRICE (no Lean)

Written 2026-12-04 by the 166th vir head on local branch `brownfield-layer`, after step 5 (RESULTS-CARES-ITEM5: the two WRITERS
satisfy the same value triple at one room, z + 2). Nothing here is a prediction; the step's PREDICTIONS file is pinned before its
first Lean.

## What step 5 left open
Step 5 compared the writers in ONE room. A version is its size function plus its writer: p1 = cares_count (1.11.0, `int len`)
then the writer in a room of exactly cares_count's value; p2 = cares_size_fixed (strlen + 2) then its writer in that room. The
fix packet's item 5 for the VERSIONS reads: off the bug, the two versions give the same result. CN4 measured it on three axes
(5,280 names); no L2 theorem states it yet.

## The relation, measured first (tools/cares_count_rel.py, output tools/cares_count_rel.out; the Lean spec `enc` transcribed)
need = |(enc s).1|, the bytes the writer writes (also on -1):
- **off the bug, enc succeeds:** count = need on 3,322 names; count = need + 1 on ONE name, `.` (D4: the root writes 1 byte, the
  count gives 2);
- **off the bug, enc returns -1:** count ≥ need + 2 on all 1,957 (the writer stops early);
- **on the bug (191):** count = need − 1 on every one (the one-byte under-size);
- p2's room: size_p2 − need ≥ 0 on every name (0 on some successful names, so z + 2 is itself tight there).
So **off the bug, p1's room always holds what the writer writes**, and on the bug it is one byte short. That is the statement.

## The parts and their price
| part | what | estimate |
|---|---|---|
| S6a | **p2's size value:** TL_cares_size_fixed_mc returns z + 2 from name's first zero z (one strlen loop; `size_t`). | 60–100 lines, 1–2 builds |
| S6b | **p1's count value:** TL_cares_count_mc returns `cntS s` (1, plus one per byte with escapes applied, plus one unless s is empty or ends in '.'), on a domain that keeps `int len` from overflowing (the count under 2^31 − 1; E1's count sentence, E1a, is checked here). | 120–200 lines, 2–3 builds |
| S6c | **The writers' values in a TIGHT room:** both writers' value proofs with `|(enc s).1| ≤ Lq` in place of `z + 2 ≤ Lq` (o4V's invariant already carries the written prefix; the room enters at c19V, v16 and blocks 28/30/31). By the generator, p1 and p2 both. | 60–120 changed lines, 2–4 builds |
| S6d | **The spec relation:** `¬ endsEscL s → |(enc s).1| ≤ cntS s`, with endsEscL defined from lab/encW's scan (the last reached label ends in an escaped '.' at s's last byte), checked against cares_native.ends_esc on the population before the pin. The hardest part: a lemma over encW's well-founded recursion. | 100–200 lines, 2–4 builds |
| S6e | **The version theorem:** for each version, its size triple (returns R) and its writer's triple in a room of R, with the SAME post, off the bug; a closed witness off the bug and a refuted instance on it (step 3's `\.`). | 30–60 lines, 1 build |
**Total ≈ 370–680 lines, 8–14 builds plus reds.** The L2 composition is by statement (the caller's allocation of R is not a term
here), a limit the pin must state.

## Recommendation
Take S6a and S6b first (independent, cheap, and S6b tests E1's count sentence), then S6d's design check, then S6c, S6d, S6e.
Row 705 (sudo item 5 at x86) follows step 6.
