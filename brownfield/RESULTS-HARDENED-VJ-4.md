# RESULTS — STATUS-vir row 739 V4: the hardened x86j headline census (pinned a10fef4)

Scored by the 175th vir head on local branch `brownfield-layer`. The order: the pin with its tool (a10fef4); the list regenerated at
5c5e0ed and the census run from the main checkout; both committed.

| id | measured | verdict |
|---|---|---|
| HG1 | `harness/headline_apps.py --selftest` (main checkout, same session): **25 arms, 0 failed**. | **HOLDS** |
| HG2 | logs/ground-brownfield-x86-hardened-5c5e0ed.out: 6 headlines; **GROUNDED** `cares_count_x86j_value`, `cares_fixed_x86j_value`, `cares_p1_x86j_value_tight`, `cares_size_x86j_value`, `cares_versions_x86j`; **UNGROUNDED** `cares_p1_x86j_value` (no application at all, named only in comments); GROUNDED-UNLOGGED 0; OPEN 0. | **HOLDS** |
| HG3 | `git diff --name-only --diff-filter=MDR a10fef4^..HEAD` lists only HEADLINES-BROWNFIELD-X86-HARDENED.tsv. | **HOLDS** |

**3 of 3 HOLD.** The one ungrounded headline is the 1.11.0 writer in the z + 2 room: its plain twin is ungrounded too (row 727's
census); the version theorem uses that writer in its TIGHT room only. A closed witness of it is a candidate queue item, not done here.

## Row 739 WHOLE: the hardened versions composition, witnessed and on its main side
- **V1** `S2BX.cares_versions_x86j` (Item5X86Ej): row 709's version theorem at x86 over the four HARDENED programs; its statement is
  row 722's plus `hbyte` and the four programs' names (token diff). RESULTS-HARDENED-VJ-1, 4/4.
- **V2** `S2BXJ.cares_versions_x86j_closedV` (X86WitEj): every argument closed at "a"; no hypothesis. RESULTS-HARDENED-VJ-2, 5/5.
- **V3** `S2BXJ.cares_versions_x86j_mainV` (X86MainEj): all four compiled hardened functions reach `done` at "a" with the right
  words, no resource disjunct; the stops 123 (count) and 647 (each writer: 608 + 39 = 3 × 13 poison statements executed).
  RESULTS-HARDENED-VJ-3, 5/5.
- **V4** the census above, 3/3.
- **17 of 17 predictions, 6 logs (bf-534..539)** against PRICE-HARDENED-VERSIONS' 6–13. Every object green at its first build;
  every red at its placed sites (1, 10 and 1 errors). The open census, run before V2's pin, caught 87 redeclared names and moved the
  witness to its own namespace (a seat card).
