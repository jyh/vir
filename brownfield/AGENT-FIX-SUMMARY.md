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
*(Both DONE since, with sudo's packet (row 766): ADDENDUM 1 below. Nothing is pushed still.)*

## ADDENDUM 1 — rows 763, 765, 766 (STATUS-vir row 767; 182nd head, at 6ce0a1a)

Written for the same Monday read; it adds no measurement. **What is new:** the second agent-written fix (sudo, B1: upstream's
escape test alone, one line), proved through the same chain as the shipped fix; and the first agent-written fix (A1) carried to
the HARDENED term, as rows 735–756 carried the upstream fixes.

| row | what | the record | builds | the red |
|---|---|---|---|---|
| 763 | B1 measured natively and through T over sudo_item5's two populations; chosen with its sizing hypothesis stated | DESIGN-SUDO-AGENT-FIX; logs/cand763-sudo-fix.out: population B (every case sized) B1 "FAULT 0 of 20202", against p2 "BUG/EQ 3820, IN/EQ 16382"; population A B1 "FAULT 20201 of 40403" (the caller under-sizes); T "disagrees with native on 0" in both | none (no Lean) | — |
| 766.1 | B1's objects and its ONE-line diff against the pinned 1.9.5p1 blob; its T blocks | tools/mk_sudo_b1.py; packets/HUNK-LOCS.md (B1's section: "mapped 2, UNMAPPED 0") | none | — |
| 766.2–3 | `unesc_packed_b1_value` (no domain clause), `unesc_versions_b1` (B1 and 1.9.5p2, one post on every caller-sized input, the bug's included), `b1_removes_domain` (p1's no-domain statement: false for p1, true for B1) | RESULTS-SUDO-B1-VALUE, "4 of 4 HOLD" | 3 (probe bf-667, bf-668, bf-669) | "EXACTLY THREE errors, at 305:11, 318:10 and 334:3" |
| 765 | `cares_count_a1_cvj_value`, `cares_versions_a1_j`: A1 over its hardened term, each its plain twin + `hbyte` last | RESULTS-CARES-A1-J, "5 of 5 HOLD" | 3 (probe bf-670, bf-671, bf-672) | "ONE error, at :87:23" |

**Read first (generators before their outputs; nothing in this range is a hand proof):** tools/sudo_fix_candidates.py (the
census B1's choice rests on); tools/mk_sudo_b1.py (the patch applied to the blob and the extraction identically);
tools/mk_sudo_b1_value.py — its `BS5` text is the one place new proof text enters: B1's block 5, composed from GreenUnescD6V1's
two arms (lines 95–143, p2's own block 5) and placed where p1's proof used its domain clause; then tools/mk_cares_a1_j.py (two
deltas composed on text: the A1 delta of mk_cares_count_a1.py on the hardened count, mk_cares_versions_a1.py's on Item5J's
hardened version theorem) and tools/check_a1j_twins.py (the "plain twin + `hbyte`" check, red-first selftest).

**Failed predictions in this range:** none (9 of 9 across the two pins; row 763 had no prediction file: it is a design census).
Caught before a pin, by the generators' own refusals: a docstring needle that did not match its source, a rename with no target,
and two legitimate name mentions the survivor checks had to be narrowed for. After the red bf-669, my first axiom read used a
lowercase-only name class and missed `d3V`/`d1V`; re-read with the full class (clean, as pinned).
**Not done:** B1 over its hardened term (row 768); x86 for either agent fix (row 769, a price first). Nothing is pushed.
