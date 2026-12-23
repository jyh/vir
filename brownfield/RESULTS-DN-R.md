# RESULTS-DN-R — STATUS-vir row 841: musl v1.1.1's __dn_expand refuted in Lean at the overflow's instance — 7 of 7 HOLD

Scored 2026-12-06 by the 206th vir head on local branch `brownfield-layer`, against PREDICTIONS-DN-R as pinned at 172c2308
(before either build). **B1's ASSUMED contract, stated with the result: under `--one-region base:end,src` the parameters `end`
and `src` point INTO base's region and enter as Int offsets; the caller guarantees 0 ≤ each offset ≤ base's length; T checks
none of it. The witness meets it (end 9 = the message's length, src 0).** Both terms are musl's text under D1.

## The result
`Brownfield.DNR.v1_refuted_D1 : ∀ Q, ¬ Triple (P2 msgD1 destD1 bBD1 bDD1) (eD (e_v1 endD1 srcD1 spaceD1) bBD1 bDD1) Q`: from
two regions holding census case T1 (the message `03 61 62 63 03 64 65 66 00` at base 0, dest's 4 cells at 9) with end 9, src 0,
space 4, no postcondition is provable for T's hardened term of musl v1.1.1's __dn_expand (CVE-2014-3484), because its S1 run
from a store meeting that precondition STICKS at movechk's probe of dest's cell 4, one past dest's four cells: the copy that
writes past `space`. The precondition is DERIVED from L2's op triples (two allocs and their writes), never asserted. The fixed
release returns -1 from the same store, and both releases return 3 on T6 (the plain name "a").

## Scoring
| id | verdict | evidence |
|---|---|---|
| DNR0 | HOLD | A fresh `python3 -I tools/mk_dn_wit.py OUT` at scoring prints both TL files IDENTICAL (dc08e944473a, 277f67f70f2e) and `cmp`s 0 against `Brownfield/DnExpandWit.lean`, as at the pin. |
| DNR1 | HOLD | bf-942 (`Brownfield.RefuteDnExpand`): `saltbuild EXIT=0` (log line 1286); 0 errors in both orders; 0 `sorry`; 0 home paths. The 7 `#print axioms` lines (log 1278–1284): `frag_v1D1` `[propext]`; `preD1`, `v1D1_v`, `v2D1_r`, `v1D2_r`, `v2D2_r`, `v1_refuted_D1` `[propext, Classical.choice, Quot.sound]`; no `sorryAx`, no `Lean.ofReduceBool`. The module built in 7.5 s (the log's own line). |
| DNR2 | HOLD | `v1D1_v`: `verdict (runIR 4000 …D1…) = (true, false, some (bDD1, 4))`: stuck at a load of (cap 9, int 4), T's `load index fault p=9 i=4`, by `decide +kernel`. Lean's step count was not measured (only ≤ 4000), as pinned. |
| DNR3 | HOLD | `v2D1_r` = `some (-1)`, `v1D2_r` = `some 3`, `v2D2_r` = `some 3`, each by `decide +kernel`: T's values and the native census's. |
| DNR4 | HOLD | `preD1` and `v1_refuted_D1` green (by `pre2` and `refute_of_stuck_e`). |
| DNR5 | HOLD | bf-943 (`attempts/RefuteDnExpandRed.lean`): `saltbuild EXIT=1`; exactly 6 errors (first needle 6, second 0), each ``Tactic `decide` proved that the proposition … is false`` (6 `is false`), at 19:15, 24:15, 29:2, 34:15, 39:2, 42:66 (DRR1–DRR6), the positions derived from the file before the build; no other error; no abort (0 `Stack overflow`; EXIT 1, not 134). |
| DNR6 | HOLD | 2 logs (bf-942, bf-943), against the bound of 3. `git diff --name-only --diff-filter=MDR 172c2308..HEAD` lists 0 files. |

## What it establishes, and what it does not
- The CVE's overflow class in Lean, at one closed instance: T's hardened term of v1.1.1 has no triple from that store. With
  RESULTS-DN-0A, both terms are elaborated and the vulnerable one is refuted where the native binary writes past `space`.
- It is one instance, not a statement over every overflow input. The hang (T2) is not refuted by any Triple (Triple is partial
  correctness); it is stage H's divergence theorem (row 842). The fixed release's safety and value are S1–S4.
