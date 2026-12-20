# PRICE-STEPS-UNESC — what a step bound for sudo's compiled fixed unescape loop needs (STATUS-vir row 1016)

Written 2026-12-20 by the 307th vir head, BEFORE any line of a claims script or an instance for it. Nothing here is proved; it is a
price, read off two printer runs, for the decision whether to build it. The program is the term `unesc_x86j` is about,
`lower2T Γuj (eTyUj size k)` (sudo 1.9.5p2's fixed loop, object-SUDO/unescape_packed_fixed.c), printed at size = 16, k = 4
(bf-1270) and at size = 1000, k = 1 (UnescPathsB.lean, bf-1271). The two censuses differ in MAIN's two constants and nowhere
else: every path, price and cycle is the same (unesc_census.out, unesc_census_b.out).

## What the printer shows (probes/steps2/UnescPaths.lean, log bf-1270; census probes/steps2/unesc_census.py, its .out)

- UnescPaths.lean is DnPaths.lean (row 1010's printer, fourth version) with the import, the namespace and the printed term
  changed by sed; nothing the printer follows is changed.
- 19 labels, 0 to 18 (labels 19 to 79 print label 18's block again: the dispatcher's default arm). 44 paths: 34 calls, 2
  returns (label 18), 8 FAULT leaves. ONE strongly connected class: labels 1 to 10, 12, 13, 15, 16.
- The words, read off the edges (census): word 4 is k (set from the argument at 0 -> 1, `w4-1` on 16 -> 1, tested `== 0` at
  label 1); word 6 is from's index (0 at 0 -> 1, `w6+1*`, a checked add, on 9 -> 10, 12 -> 3 and 16 -> 1, and on no other edge);
  word 5 is to's index (`w5+1*` on 12 -> 3 and 15 -> 16, `w5-1*` on 17 -> 18); words 10, 11 are the from capability, 8, 9 the
  user_args capability; word 3 is size.
- Loads: 37 of the from capability (w10, w11), at index w6 or w6 + 1, and 8 of them at -1 (the FAULT leaves; *corrected
  2026-12-20 after row 1017's non-author read, F6*); 4 of user_args (w8, w9). Stores: 8, all into user_args.
- 24 let-blocks on paths, each the hardened byte test (`0 <= M <= 255`, return) or a load at index -1 (a FAULT leaf): dn's shape.
- Tests (bracketed ones, both arms counted): 12 on a loaded cell (the byte tests of the C: `\\`, `\0`, `' '`, 9 to 13), 18
  equalities with 0 of a checked index (w6 + 1, w5 + 1, w5 - 1), 4 room tests (`size - to < 1`), 2 on k; and label 18's
  unbracketed test of word 12. StepsCheckL's `arithL` folds `eq` of two constants only (StepsCheckL.lean:77), so the 18 read as
  top: both arms walked, no refinement.
- **Every elementary cycle advances word 6** (36 cycles, 0 that do not). The price per advance, largest first: 19,187 for
  3 -> 4 -> 5 -> 6 -> 7 -> 8 -> 10 -> 12 -> 3 (a backslash followed by a byte from 9 to 13, tab to carriage return: isspace, so
  no escape and one advance), 14,648 for 3 -> 4 -> 5 -> 6 -> 10 -> 12 -> 3 (a backslash followed by a space), 13,239 for the
  outer trip 1 -> 2 -> 3 -> 13 -> 15 -> 16 -> 1. An escape advances twice
  (at 9 and at 12), so it is cheaper per advance.

## Which checker, by rule

| what the term has | rule | checker |
|---|---|---|
| let-blocks with FAULT leaves at index -1 | chkK's letE / `chkLet`, `negIdx` | StepsCheckK (and G) |
| d = toNat (w11 - w6), w6 = 0 at entry | D-ZERO (`zi`), D-IDX (checked adds of 1), D-LOAD at offsets 0 and 1 | StepsCheckL's, kept by K |
| stores into another capability | accepted with no refinement (chkL's and chkK's `.store`) | L, K |
| byte, room, flag and index-equality tests | read as top: both arms walked, the box unchanged | L, K |
| k (word 4) | X-MOP (`w4-1`), X-TEST (`== 0`), if a claim wants an x term | L, K |

So the claim is `a + rd * d` on StepsCheckK's box, with no new rule: rd = 19,187 (the largest price per advance above), d =
toNat (Lf - index) with the index 0 at entry, so `a + 19,187 · Lf` at the start, Lf the from capability's length. An x term in k
does not lower the rate, because the worst cycle is an inner one.
**StepsCheckK has never been instantiated:** its `cheap_mainK` has `cheap_mainL`'s conclusion (startL, EntL, ParL), and dn went
through G, K's rules merged with a second measure. A first instance may find a gap in K that G's copy does not have.

## The price
1. `unesc_claims.py`: chkK modelled as dn_claims.py models chkG (its let-block and FAULT-leaf rules) with strlcpy_claims.py's
   single measure; per-label claims derived from the log, every path re-checked. No Lean.
2. `mk_uj_steps.py`: mk_sv_steps.py's text with K's names (labelsK, cheap_mainK) and unesc_x86j_reaches's premises (TotalUj.lean,
   compared as text), the j twin's start as mk_dn_steps.py has it.
3. Builds: the instance (`uj_labels` by the kernel, with size and k left variables, as dn_labels), the top theorem, a closed call.
   Row 1009 (L's first instance) built bf-1230 to bf-1236, 7 builds (RESULTS-STEPS-STRLCPY); row 1010 took 18 after its printer,
   of which 3 for K's arms A and B and 2 for G's instance (RESULTS-STEPS-DN, "The route, in builds"). Estimate 5 to 10, the first
   instance of K the risk.
4. RESULTS-STEPS-UNESC with predictions pinned before step 1, and a non-author read.

## Wrong if
The claims script finds a path K refuses that this page calls accepted; or, with size and k left variables in the kernel's
check, a path or price differs from these two runs (two pairs of constants were printed, not every pair).
