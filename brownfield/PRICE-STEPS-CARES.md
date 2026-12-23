# PRICE-STEPS-CARES — what a step bound for c-ares 1.11.0's compiled count needs (STATUS-vir row 1018)

Written 2026-12-20 by the 308th vir head, BEFORE any line of a claims script or an instance for it. Nothing here is proved; it is a
price, read off one printer run, for the decision whether to build it. The program is the term `cares_count_x86j_value` is about,
`lower2T Γkj eTyKj` (c-ares 1.11.0's count function, object-CARES/cares_count.c, the VULNERABLE count of CVE-2016-5180, as T's
HARDENED `--poison-join` term). The term has no parameters, so one run prints it whole (probes/steps2/CaresPaths.lean, log bf-1280).

## What the printer shows (probes/steps2/CaresPaths.lean, log bf-1280; census probes/steps2/cares_census.py, its .out)

- CaresPaths.lean is UnescPaths.lean (row 1016's printer) with the import, the namespace and the printed term changed by a script
  (kept in the seat's kit of row 1018); nothing the printer follows is changed. `report`'s four entry words are
  kept; the term reads two (name's capability).
- cares_census.py is unesc_census.py with the index word an argument and the test forms generic (a script in the same
  kit). One defect of the copy, found on this log: a word the printer names (`<VIRL2.MOp.chk … w1, 1>`) holds spaces, which the old
  split broke on; a words line now splits at ` N:` only. Run on unesc's log bf-1270 with index word 6, the new script prints what
  unesc_census.out prints but for the tests' labels (the same 36 tests, 44 paths, 36 cycles), before and after that fix.
- 11 labels, 0 to 10 (labels 11 to 79 print label 10's block again: the dispatcher's default arm). 23 paths: 17 calls, 1 return
  (label 10), 5 FAULT leaves. ONE strongly connected class: labels 1 to 6, the `for` loop.
- The words, read off the edges: word 2 is p's index into name (0 at 0 -> 1; `w2+1*`, a checked add, on 4 -> 5 and 6 -> 1 and on
  no other edge); words 3, 4 are name's capability (base, length: every load reads them); word 1 is len (1 at 0 -> 1; a checked
  32-bit add of 1 on 5 -> 6 and 9 -> 10, printed by name).
- Loads: 22, all of name's capability: at index w2 (labels 1, 2), w2 + 1 (label 3: `*(p + 1)`), w2 - 1 (label 8: `*(p - 1)`), the
  constant 0 (label 7: `*name`), `w2*` (labels 4 and 6, after the index test), and 5 at -1 (the FAULT leaves). Stores: none.
- 15 let-blocks on paths, each the hardened byte test (`0 <= M <= 255`, else a load at -1, a FAULT leaf): dn's and unesc's shape.
- Tests (both arms counted): 10 on a loaded cell (`*p != 0`, `*p == '\\'`, `*(p + 1) != 0`, `*name != 0`, `*(p - 1) != '.'`),
  4 equalities with 0 of a checked index (`w2+1* == 0`, labels 4 and 6). StepsCheckL's `arithL` folds `eq` of two constants only,
  so all 14 read as top: both arms walked, no refinement.
- **Every elementary cycle advances word 2** (8 cycles, 0 that do not). The price per advance, largest first: 2,011 for
  1 -> 2 -> 3 -> 5 -> 6 -> 1 (a backslash followed by a zero byte: no skip, one advance), 1,883 for the same labels by the other arm
  of label 6's index test, 1,562 for 1 -> 2 -> 5 -> 6 -> 1 (any byte but a backslash). An escape (1 -> 2 -> 3 -> 4 -> 5 -> 6 -> 1)
  advances twice for at most 2,439, 1,219.5 per advance.
- The exit: 1 -> 7 (`*p == 0`), then `if (*name && *(p - 1) != '.') len++` at labels 7 to 9, and label 10 returns len.

## Which checker, by rule

| what the term has | rule | checker |
|---|---|---|
| let-blocks with FAULT leaves at index -1 | chkK's letE / `chkLet`, `negIdx` | StepsCheckK (and G) |
| d = toNat (w4 - w2), w2 = 0 at entry | D-ZERO (`zi`), D-IDX (checked adds of 1), D-LOAD at offsets 0 and 1 (`ldRef`, `0 ≤ c`) | StepsCheckL's, kept by K |
| the loads at w2 - 1 and at the constant 0 (after the loop) | accepted with no refinement (`ldRef` refines only at an offset `c ≥ 0` of the index) | L, K |
| byte and index-equality tests | read as top: both arms walked, the box unchanged | L, K |
| len (word 1) | no rule needed: no claim reads it | - |

So the claim is `a + rd * d` on StepsCheckK's box, with no new rule, as for unesc (row 1017): rd = 2,011 (the largest price per
advance above), d = toNat (Ln - index) with the index 0 at entry, so `a + 2,011 · Ln` at the start, Ln name's capability length.
The exit path from label 1 costs 378 + 514 + 574 + 393 + 291 = 2,150 after the loop, so a is near 2,300; the claims script derives it.
K has one instance now (row 1017, `unesc_x86j_steps`), so this would be its second; nothing in this term is outside what that one met.

**A bound in z, not Ln.** `cares_count_x86j_value`'s premises name z, the index of name's first zero (z < Ln). A bound in z
(`a + 2,011 · (z + 1)`) needs a measure on memory, as StepsCheckZ gave strlcpy (row 1012), together with K's let-block and FAULT
rules, which Z does not have: a merge of two checkers (as G merged K's rules with a second measure), not a price of this page. The
Ln bound comes first; the z bound is a separate row if wanted.

## The price
1. `cares_claims.py`: unesc_claims.py with this term's words (index 2, capability 3 and 4; no x term, no second capability); per-label
   claims derived from the log, every path re-checked. No Lean.
2. `mk_kj_steps.py`: mk_uj_steps.py's text with this term's names and `cares_count_x86j_value_reaches`'s premises (TotalKj.lean,
   compared as text by premises_same.py), the header saying "returns its value" (the term writes nothing: its answer is the value).
3. Builds: the instance (`kj_labels` by the kernel; no variables), the top theorem, the controls, a closed call (ClosedKj.lean's).
   Row 1017 (K's first instance) took 3 builds after its pin (bf-1272 to bf-1274) and one after its read (bf-1275). Estimate 3 to 6.
4. RESULTS-STEPS-CARES with predictions pinned before step 1, and a non-author read.

## Wrong if
The claims script finds a path K refuses that this page calls accepted; or the census's cycles, prices or word changes differ from
the claims model's own walk of the same log.
