# PREDICTIONS: the cJSON comparator gates its population (STATUS-vir row 893, a non-author read's LOW 1 on row 888)

Written 2026-12-08 (vir 242nd head) at brownfield-layer afb5bf35, before any edit to tools/cjson_minify_diff.py. The non-author
read of row 888 (evidence, 2026-12-07) found that the comparator prints `population: N` and `table: N rows` but does not refuse
when they differ: with the table's last row dropped (its M-short) it read rc 0, "agree 11110 of 11110". RESULTS-CJSON-DIFF's
verdict is safe, because T2 pins 199,998 runs, but the tool alone would pass a short or re-ordered table green.

**The change:** after the table is read, the comparator refuses (rc 2, one REFUSED line naming the row count, the case count and
the first index where they part) unless the table's keys are exactly `cases_888.cases()`, in order. Nothing is printed on a
match, so a passing run's output is unchanged.

**Instrument:** the reader's own harness (vir-r888-mutants.py: modes cut to two, the TABLE pointed at mutated copies; arms
CONTROL, M-flip, M-asan, M-short), run unchanged, plus one arm of mine, M-swap (rows 1 and 2 exchanged: a re-ordered table, the
same length).

- **G1 (red first, the tool as it is):** CONTROL rc 0; M-flip rc 1; M-asan rc 1; M-short **rc 0** (the defect, reproduced); M-swap
  **rc 1** (a swap makes two cases meet the wrong native rows, which the per-case comparison catches, so the gate is not the only
  defence there; M-short is the shape only the gate can see).
- **G2 (after the gate):** CONTROL rc 0, agree all; M-flip rc 1; M-asan rc 1; M-short **rc 2**, REFUSED at index 11110 (11110 rows
  for 11111 cases); M-swap **rc 2**, REFUSED at index 1.
- **G3:** the full run on the real table (all 18 modes) prints output byte-identical to the committed
  object-NEXT887/diff888/diff.out (cmp 0): 199,998 runs agree.
