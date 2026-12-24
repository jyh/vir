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

*(2026-12-08, O111: the "what" column is shorthand and drops caps: 762.2's count carries `hK`, its value below 2^31, and
762.4's post `hlab` and `hz63`. The shipped twins carry the same caps, so each comparison the table makes stands.)*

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
| 763 | B1 measured natively and through T over sudo_item5's two populations; chosen with its sizing hypothesis stated | DESIGN-SUDO-AGENT-FIX; logs/cand763-sudo-fix.out: population B (every case sized) B1 "FAULT 0 of 20202", against p2 "BUG/EQ 3820, IN/EQ 16382"; population A B1 "FAULT 20201 of 40403" (the caller under-sizes); T "disagrees with native on 0" in both *(2026-12-24: in population A, T "ran 30302 (D = 0 skipped)" of the 40403; in population B, 20202 of 20202)* | none (no Lean) | — |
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
*(All DONE since, with A1's x86 theorems grounded at a concrete name: ADDENDUM 2 below. B1's x86 theorems are not yet grounded.)*
*(2026-12-24: they are grounded since, by row 774: the note that ends ADDENDUM 2.)*

## ADDENDUM 2 — rows 768–771 (STATUS-vir row 773; 183rd head, at 8aecec4)

Written for the same Monday read; it adds no measurement. **What is new:** B1 over its hardened term; x86 priced; BOTH
agent-written fixes, hardened, proved THROUGH x86 by G, each with its version theorem against the shipped fix and no domain or
off-bug hypothesis *(2026-12-08, O111: B1's x86 value theorem still carries `hSD`, the sizing hypothesis ADDENDUM 1 states for
row 763, which p2's `unesc_x86j` does not; it is neither a domain nor an off-bug clause; 2026-12-24: B1's x86 version theorem
`unesc_versions_b1_x86j` carries `hSD` too)*; and A1's two x86 theorems grounded at the name "a" with no resource exit. Every figure below is quoted from the
file beside it.

| row | what | the record | builds | the red |
|---|---|---|---|---|
| 768 | `unesc_packed_b1_cvj_value`, `unesc_versions_b1_j`, `b1_removes_domain_j`: B1 over its hardened term | RESULTS-SUDO-B1-J, "5 of 5 HOLD" | 4 (probe bf-673, bf-674, bf-675 SPENT, bf-676) | "ONE error, at :167:29" |
| 769 | x86 for both agent fixes priced from six measured template chains | PRICE-AGENT-FIX-X86, "Recommendation: H." (hardened only; "18–30" logs, an estimate) | none (no Lean) | — |
| 770.1 | B1's hardened x86 stages 1–3: six S2B/*Bj files | RESULTS-SUDO-B1-X86J-1, "5 of 5 HOLD." | 2 (bf-677, bf-678) | "ONE error, at :113:19" |
| 770.2 | `unesc_b1_x86j_value` (G's statement) and `unesc_versions_b1_x86j` (B1 and p2 at x86) | RESULTS-SUDO-B1-X86J-2, "4 of 5 HOLD; Y4 PART FALSE." | 2 (bf-679, bf-680) | "TWO errors", not one: ":62:76" as pinned and a whnf timeout at ":17:0" |
| 771.1 | A1's hardened x86 stages 1–3: six S2B/*KA1j files, block 8 dropped | RESULTS-CARES-A1-X86J-1, "4 of 5 HOLD; Z4 PART FALSE (its column)." | 2 (bf-681, bf-682) | "exactly ONE error", at ":57:23" (pinned :57:19) |
| 771.2a | `cares_count_a1_x86j_value` (G's statement) and `cares_versions_a1_x86j` (A1 and 1.12.0 at x86, every name *(2026-12-24: "every" drops the off-bug hypothesis alone; the statement has `hK` (A1's count below 2^31), `hlab` and `hz63`, the caps that the note of 12-08 under this page's first table names for rows 762.2 and 762.4, and `hbyte`)*) | RESULTS-CARES-A1-X86J-2, "5 of 5 HOLD." | 2 (bf-683, bf-684) | "ONE error, at :122:4" |
| 771.2b | A1's two x86 theorems grounded at "a": closed witnesses and main sides | RESULTS-CARES-A1-X86J-3, "9 of 9 HOLD." | 6 (probes bf-685, bf-686; bf-687; reds bf-688..690) | "3 errors" (R1); "ONE error, at :19:81" (R2); "ONE error, at :24:77" (R3) |

**Read first (generators before their outputs):** the two places proof text is composed, both B1's block 5:
tools/mk_sudo_b1_j.py (row 766's block-5 arm with the hardened names and `vrunVJ`, in place of d3V's domain step) and
tools/mk_sudo_b1_x86j_s123.py's Src delta (p2's own block-5 lemma from S2B/SrcUj.lean, p2's two extra state slots dropped);
everything else in the range is a token twin or a listed replacement: tools/mk_sudo_b1_x86j_s4.py, tools/mk_cares_a1_x86j_s123.py (A1 drops block 8: a lemma removed,
none added), tools/mk_cares_a1_x86j_s4.py, and tools/mk_cares_a1_x86j_s5.py (its two versions files are DELTAS that import row
739's; a control checks the derived blocks against X86WitEj.lean byte for byte).

**Failed predictions in this range:** Y4 (row 770 stage 2: the backward red added a whnf timeout, and the failed theorem printed
no axioms; the rule: an axiom line counts only beside its log's EXIT=0 and zero errors) and Z4 (row 771 stage 1: the red's
column; A1's default tag is 9, so the block lookup fails before the tag check). Each in its RESULTS file with its rule. 32 of 34
predictions hold across the six pins. bf-675 is a spent log, not a measurement (RESULTS-SUDO-B1-J).
**A miss in the price (row 769), found by row 771 stage 2b's instrument:** its template table lists the hardened p1 chain (row
745) without its closed-witness stage (S2B/X86WitUnj.lean, tools/mk_unesc_wit_j.py, PREDICTIONS-HARDENED-WUJ-1), so option H
priced B1 without one. harness/headline_apps.py reads `unesc_b1_x86j_value` and `unesc_versions_b1_x86j` UNGROUNDED
(RESULTS-CARES-A1-X86J-3, Q5): STATUS-vir row 774.
**Not done:** B1's closed x86 witnesses (row 774); the plain x86 chains (row 772, option P, held to this read). Nothing is pushed
(row 523's hold).
*(Row 774 DONE since, same head: RESULTS-SUDO-B1-X86J-3, "5 of 7 HOLD; B1W5 FALSIFIED; B1W7 PART FALSE" (a red on the heavy
exact byte count aborted, bf-693; its pinned replacement held); S2B/X86WitBj grounds both of B1's x86 theorems; all 23 hardened x86
headline theorems read GROUNDED. Read tools/mk_sudo_b1_x86j_s5.py before its output.)*
