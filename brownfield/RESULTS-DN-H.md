# RESULTS-DN-H — STATUS-vir row 842: musl v1.1.1's __dn_expand NEVER STOPS at census case T2, in Lean — 7 of 7 HOLD

Scored 2026-12-06 by the 207th vir head on local branch `brownfield-layer`, against PREDICTIONS-DN-H as pinned at 1596f622
(§0, the statements, committed at fc77a426 before any build; §1–§2 pinned before bf-946 and bf-947). **B1's ASSUMED contract,
stated with the result: under `--one-region base:end,src` the parameters `end` and `src` point INTO base's region and enter as
Int offsets; the caller guarantees 0 ≤ each offset ≤ base's length; T checks none of it. The witness meets it (end 2 = the
message's length, src 0).** Both terms are musl's text under D1.

## The result
`Brownfield.DNH.v1_diverges_D3`: from two regions holding census case T2 (the message `C0 00` at base 0, a compression pointer
to itself; dest's 10 cells at 2) with end 2, src 0, space 10, the store meets the precondition and is well formed, and **every
configuration the ⟶₂ run of T's hardened term of musl v1.1.1's __dn_expand reaches has a step**: the run never returns and never
faults (`v1_never_returns_D3`). This is the hang stated where it can be stated: `Triple` is partial correctness, so no triple
refutes it (PRICE-MUSL-DN-0B §1). **The contrast:** from the same store the fixed release's run REACHES a `ret`
(`v2_returns_D3`), returning -1 (`v2D3_r`).

The route is generic and reusable (Brownfield/Diverge.lean, no musl in it): an IR run back at its own state after p + 1 steps
never stops (`irn_cycle_never_stops`); two kernel facts about `runIR` give such a cycle (`never_stops_of_runIR_cycle`); and the
compiler's S1 theorem carries "the IR never stops" back to ⟶₂ (`src_never_stops`). The kernel's two facts compare WHOLE IR
states (code, environment, frames, store) through a new instrument (Brownfield/IRDecEq.lean): a structural Bool equality on the
IR's operands and code, proved sound and reflexive, since the deriving handler refuses nested inductives (bf-944).

## Scoring
| id | verdict | evidence |
|---|---|---|
| DNH0 | HOLD | At scoring, `python3 -I tools/mk_dn_wit.py OUT` prints both TL files IDENTICAL (dc08e944473a, 277f67f70f2e) and `cmp`s 0 against `Brownfield/DnExpandWit.lean`; `--h OUT` `cmp`s 0 against `Brownfield/DnExpandWitH.lean`; as at the pin. |
| DNH1 | HOLD | bf-946 (`Brownfield.DivergeDnExpand`): `saltbuild EXIT=0` (log line 1300); 0 errors in both orders; 0 `sorry`; 0 home paths. Exactly 13 own `#print axioms` lines (log 1286–1298): `frag_v1D3`, `frag_v2D3` `[propext]`; the other 11 (`never_stops_of_runIR_cycle`, `src_never_stops`, `preD3`, `cyc_step`, `cyc_eq`, `cyc_not_at_106`, `cyc_not_period_123`, `v1_diverges_D3`, `v1_never_returns_D3`, `v2D3_r`, `v2_returns_D3`) `[propext, Classical.choice, Quot.sound]`; no `sorryAx`, no `Lean.ofReduceBool`. Diverge built in 1.1 s and DivergeDnExpand in 3.7 s (the log's own lines). |
| DNH2 | HOLD | `cyc_step` (a step at 107) and `cyc_eq` (`runIR (107 + (123 + 1)) s3 = runIR 107 s3`) by `decide +kernel`; the instrument's NO controls `cyc_not_at_106` and `cyc_not_period_123` (each `decide (…) = false`) by `decide +kernel`: the kernel compared two DIFFERENT heavy states twice without overflow. |
| DNH3 | HOLD | `v1_diverges_D3` and `v1_never_returns_D3` green, by `never_stops_of_runIR_cycle` and `src_never_stops`. |
| DNH4 | HOLD | `v2D3_r` = `some (-1)` by `decide +kernel`; `v2_returns_D3` green (S1's converse on the finished IR run). |
| DNH5 | HOLD | bf-947 (`attempts/DivergeDnExpandRed.lean`): `saltbuild EXIT=1` (log line 1322); exactly 5 errors (the alternation 5, plain `grep -c error` 5): 4 ``Tactic `decide` proved that the proposition … is false`` (4 `is false`) at 15:17, 19:23, 23:27, 27:15 (DHR1–DHR4) and `omega could not prove the goal` at 35:2 (DHR5), the positions derived from the file before the build; no other error; no abort (0 `Stack overflow`; EXIT 1, not 134). |
| DNH6 | HOLD | 4 logs (bf-944 the refused derivation, bf-945 the probe, bf-946, bf-947), against the bound of 5. `git diff --name-only --diff-filter=MDR 1596f622..HEAD` lists 0 files. |

## What it establishes, and what it does not
- The CVE's second failure, the reference loop, in Lean at one closed instance: with RESULTS-DN-R, musl v1.1.1 is shown to
  overflow at T1 and to hang at T2, and v1.1.2 to return -1 at both.
- A divergence theorem with a reusable route: any accepted program whose IR run the kernel finds periodic diverges at the
  source. The instrument (decidable IR-state equality) is new and is sound by proof, not by test.
- It is one instance, about S1 (the IR), not the x86 code. Lean's IR cycle (from step 107, period 124) sits one step after T's
  interpreter's (106, 124) at this store, as v1.1.2's finish does (319 against T's 318): an observation at one store.
- Next: S1–S4 for v1.1.2 (PRICE-MUSL-DN-0B §2), the fixed release's safety and value.
