# RESULTS-MUSL-ITEM5-P5D — STATUS-vir row 860, P5d: packet part 5 for musl, TOTAL, scored

Scored 2026-12-07 by the 228th vir head on local branch `brownfield-layer`, against PREDICTIONS-MUSL-ITEM5-P5D pinned at
**ecb9476f** before any build. **8 of 8 HOLD.**

Two logs, both P1, foreground on an idle queue (04:06:38–04:06:54 PST, by `date` before and after each call):

| log | target | `saltbuild EXIT` | sha256/16 | lines |
|---|---|---|---|---|
| bf-1017 | `Brownfield.DnItem5` | 0 | f9dc443dea03d433 | 1576 |
| bf-1018 | audit `attempts/DnItem5Red.lean` | 1 | 948ddef3513befec | 1615 |

## What is now proved
`Brownfield.DNV.Item5.dn_item5 : DnItem5`. For every base region of bytes holding a message (B1, end ≤ 65,535) and every dest
region of exactly `space` cells (an i32 ≥ 0), **on the domain `dnDom1`** (v1.1.1's walk ends within v1.1.2's bound, and every
label it copies keeps |out| + b + 1 ≤ min(space, 254)), musl v1.1.1's closed term and v1.1.2's closed term satisfy the SAME
`TripleH` from the same precondition: no run of either faults, each RETURNS, and each return is `dnSpec`'s value with dest
holding the spec's cells over its old contents and base unchanged. That is packet part 5 ("nothing changes off the bug") for
musl at L2, total: on the domain the fix changes nothing, including whether the run stops.

It is assembled from statements, with no new proof of either term: P5c's `dn1_claim` at fuel `dnBound end` (its END hypothesis
from P5b's `dnSpec1_dom`; its COPY hypothesis, room = space, from the domain's room min(space, 254) by the new
`fits1_room_mono`), beside H3's `dn_total`. Witnessed at D2 and D4 (`item5_witness_D2`, `item5_witness_D4`: the domain decided
by the kernel, the store meeting the precondition and well formed) and, for `dnFits1_S1`, at D4 where a label is copied.

## Scores
| id | score | evidence |
|---|---|---|
| P5D-1 | HOLD | bf-1017 `saltbuild EXIT=0`; 0 errors in both orders (`:L:C: error` 0, `^error: …:L:C:` 0) and plain `grep -c error` 0; 0 `sorry`; `[880/880] Built Brownfield.DnItem5 (1.8s)`; 0 home paths. Green at its first build. |
| P5D-2 | HOLD | 6 axiom lines from `Brownfield/DnItem5.lean:` (lines 122–127): fits1_room_mono [propext]; room254_le_space and dnFits1_S1 [propext, Quot.sound]; dn_item5 and both witnesses [propext, Classical.choice, Quot.sound]. No `sorryAx`. |
| P5D-3 | HOLD (vacuous) | P5D-1 held, so there was no failure to place. |
| P5D-4 | HOLD | bf-1018 `saltbuild EXIT=1`, no abort; exactly 6 errors in the first order, 0 in the second, plain `grep -c error` 6: 28:29 ×2 (M1, `Application type mismatch` at `hr` in `le_trans hf.left hr`), 45:35 (M2, `hD` against `DNS.dnDom1`), 47:30 (M2, `hD.right : True` against `DNS.dnFits1 … = true`), 66:70 and 83:70 (R1, R2: ``Tactic `decide` proved that the proposition`` `DNS.dnDom1 (msgOf DNW.bBD1 …)` / `(msgOf DNW.bBD3 …)` `is false`). |
| P5D-5 | HOLD | No other site: line 48 (M2's final `exact`) carries no error, nor do R1's and R2's precondition arguments. |
| P5D-6 | HOLD | `dn_item5`'s block names no `unique`, `rw`, `simp` or rewrite (a count of 0 over its 9 lines); `room254_le_space (space : Int)` has no hypothesis. |
| P5D-7 | HOLD | 2 logs. Proof-bearing blocks 44 lines (17 + 2 + 8 + 8 + 9, by the generator's block rule), within the price's 20–50; the file 127 lines by wc. |
| P5D-8 | HOLD | `git diff --name-only --diff-filter=MDR ecb9476f^..HEAD` lists nothing at this commit (P5d adds files and edits none); `tools/mk_dn_item5.py --check` `witness cmp 0`, `--red-check` `red cmp 0`; open_census 0 findings over the two Lean files at the pin. |

## What the controls show
- **M1** (rooms reversed) reds exactly at the copy case, twice (the next byte's 46/0 split): the room order is used there and
  nowhere else, as P5b's M1/M2 showed for the rooms of `walk1_eq_walk`.
- **M2** (the COPY clause replaced by True) reds at both uses of the clause: P5b's relation needs the whole domain, and the
  room lift needs COPY. The mutated statement is false at D1 (END holds, v1.1.1 overflows), so the red is the expected one.
- **R1, R2:** the domain is false at D1 (OVERFLOW) and D3 (HANG), decided by the kernel through `msgOf`.

## FINDING: two sentences in the plan were wrong in the cheap direction
- **No uniqueness step.** The price (row P5d: "by rewriting"), P5b's results and bank 227 planned `dnSpec1_dom_unique`.
  P5c's claim takes the fuel and the result as arguments, so `n := dnBound end`, `r := dnSpec …` meet `dnSpec1_dom` exactly;
  `dnSpec1_dom_unique` stays proved and unused by P5d.
- **No `0 ≤ space`.** Bank 227 said min(space, 254) ≤ space needs it; it holds for every Int.
Copies of the superseded sentence (census by `grep -F dnSpec1_dom_unique` over brownfield's .md and .lean, the STATUS file and
the seat's memory record, plus PRICE-MUSL-ITEM5 row P5d's "by rewriting", read): RESULTS-MUSL-ITEM5-P5B lines 20 and 63,
RESULTS-MUSL-ITEM5-P5C line 49 and PRICE-MUSL-ITEM5 take a dated ADDENDUM line in the next commit; bank 227 is a dated record; PREDICTIONS-MUSL-ITEM5-P5B line 16 and -P5C line 65 are pinned records and the
docstrings at Brownfield/DnRel1.lean:101 and Brownfield/GreenDn1H2.lean:8 belong to built modules, so they are left as they
are and this section supersedes them. The STATUS-vir row and the seat's brownfield card are corrected at stamp and bank.

## Next
P5e: each clause of the domain is necessary. OVERFLOW by `v1_refuted_D1` (exists); CLAMP at T4 and BOUND at T11 by
`dn1_claim` and `dn_total` at those arguments with the specs decided (v1.1.1 returns 256 and 2, v1.1.2 returns −1); HANG by
H3's `hang_pair_D3`. Priced 40–100 lines, 1–2 builds.
