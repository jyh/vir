# AGENT-FIX-SUMMARY — the first agent-written fix packet, rows 761–762 (STATUS-vir row 764)

Written 2026-12-05 by the 181st vir head on local branch `brownfield-layer` at 4cf4758, for the Monday non-author read (rows 723,
742). It adds no measurement: every figure is quoted from the file named beside it. HARDENED-SUMMARY is the record for the
hardened rows; this page is the record for the agent-written fix.

**What is new.** Until row 761 both fix packets carried UPSTREAM's fix. The square's part 1 asks for an agent-written diff, and
O111 for fixes "as easy to understand as possible". Row 761 wrote three candidate patches to c-ares 1.11.0's size count and
chose one by measurement; row 762 proved the chosen one through the same chain as the shipped fix.

| row | what | the record | builds | the red |
|---|---|---|---|---|
| 761 | three candidates measured natively (ASan) and through T over the census; A1 chosen | DESIGN-CARES-AGENT-FIX; logs/cand761-cares-fix.out: every candidate "EQ/bug 191, EQ/off 5280" against p2, "T disagrees with native on 0 of 5471" | none (no Lean) | — |
| 762.1, .5 | A1's objects and its ONE-hunk diff against the pinned 1.11.0 blob; its T blocks | tools/mk_cares_a1.py; packets/HUNK-LOCS.md (third pair: "mapped 4, UNMAPPED 0") | none | — |
| 762.3 | `cares_rel_a1`: for every name, the writer's bytes ≤ A1's count | RESULTS-CARES-A1-REL, "2 of 4 HOLD; AR2 PART FALSE; AR3 FALSIFIED" | 2 (bf-660, bf-661) | 6 errors (5 pinned + :74:2) |
| 762.2 | `cares_count_a1_value`: A1's count returns cntA1 | RESULTS-CARES-A1-COUNT, "4 of 4 HOLD" | 3 (probe bf-662, bf-663, bf-664) | "ONE error, at :208:72" |
| 762.4 | `cares_versions_a1`: A1 and 1.12.0, one post on every name, the bug's witness included | RESULTS-CARES-A1-VERSIONS, "4 of 4 HOLD" | 2 (bf-665, bf-666) | "ONE error, at :40:4" |

**Read first (the one proof NOT generated, then the generators before their outputs):** Brownfield/GreenCaresRelA1.lean (adapted
by hand from GreenCaresRel's `rel_main`: the off-bug hypothesis removed; its header names every change); tools/cares_fix_candidates.py
(the census the choice rests on); tools/mk_cares_a1.py (the patch applied to the blob and the extraction identically);
tools/mk_cares_count_a1.py (15 renames, the tail by listed replacements, the i8 byte test); tools/mk_cares_versions_a1.py.

**Failed predictions in this range:** AR2 (axioms a strict subset of the pin) and AR3 (6 errors, not 5: one where `simp` cannot
unfold `lastB` on a TRUE goal), both in RESULTS-CARES-A1-REL with the rule each draws. Every other prediction holds (10 of 12).
**Not done:** A1's hardened twins (row 765); the same design for sudo (row 763). Nothing is pushed (row 523's hold).
