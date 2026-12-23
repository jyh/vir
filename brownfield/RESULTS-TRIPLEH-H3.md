# RESULTS-TRIPLEH-H3 — STATUS-vir row 862 H3: `dn_total` and the hang's pair at D3 on one semantics, scored

Scored 2026-12-07 by the 224th vir head on local branch `brownfield-layer`, against PREDICTIONS-TRIPLEH-H3 pinned at
**62da30aa** before any build. Four logs, all P1, foreground, on an idle queue (02:37:30–02:38:22 PST by `date`):

| log | target | `saltbuild EXIT` | sha256/16 | lines |
|---|---|---|---|---|
| bf-1004 | `Brownfield.DnTotal` | 0 | 2d1a70f43713b414 | 1,518 |
| bf-1005 | audit `attempts/DnTotalRedPlain.lean` | 1 | 5bc07a9cf41c983b | 1,530 |
| bf-1006 | audit `attempts/DnTotalRedValue.lean` | 1 | fad4c71ec7a14da2 | 1,538 |
| bf-1007 | audit `attempts/DnTotalRedHang.lean` | 1 | 4dc2ce79983f43c3 | 1,533 |

**6 of 8 HOLD, 2 PART FALSE.** Both PART FALSE verdicts are needle defects in this page's pin. The object held everywhere.
`dn_total` is green at the first build: the total claim, written out, is a theorem. At D3, on L2's `Steps₂`/`Step₂` and from one
configuration, v1.1.1's run never stops and v1.1.2's run reaches a `ret` whose value is the spec's −1. That `ret` comes from the
general theorem, with no run of the term. Each of the three reds fired at its pinned site with one error and no timeout.

## Scores
| id | verdict | measured |
|---|---|---|
| H3-1 | **HOLD** | bf-1004 `saltbuild EXIT=0`. Errors 0 by `:L:C: error` and 0 by `^error: …:L:C:`; plain `grep -c error` 0; 0 `declaration uses 'sorry'`; 0 lines naming `(deterministic) timeout` or `maxHeartbeats`. `Built Brownfield.DnTotal (4.2s)`. |
| H3-2 | **PART FALSE** | The needle as pinned reads **49** lines naming `'Brownfield.DNV.Tot.`, not 5. The extra 44 are H2's four twins' `#print axioms` lines, which lake REPLAYS from the up-to-date imports (GreenDnJH.lean:89 through GreenDnJH4.lean:177), and they share the namespace prefix. DnTotal's OWN lines (DnTotal.lean:79–83) are exactly 5, one per theorem, none naming `sorryAx`: four read `[propext, Classical.choice, Quot.sound]` and `specD3` reads `[propext]`. The object meets the intent; the pinned needle did not separate own lines from replayed lines (a memory card already says to; I keyed on the namespace instead of the file). |
| H3-3 | **HOLD** | `specD3` is green (inside bf-1004): S1a's spec returns −1 at D3. |
| H3-4 | **HOLD** | Green at bf-1004, the first build of record, with no repair: 1 build against the price's 1–2. Lines: 46 code (83 by wc), inside the price's 20–60 on code. All hand lines. |
| H3-5 | **PART FALSE** | bf-1005 `saltbuild EXIT=1`, no abort; exactly ONE error by the union of both orders, at **28:2** as pinned; 0 timeout lines. The message reads `Type mismatch` with a capital T: `DNV.dn_claim` has type `DnClaim` but is expected to have the written `∀ …, TripleH …`. The pinned needle `type mismatch` occurs 0 times by `grep -c -F`; `Type mismatch` occurs once. H2's RESULTS had recorded the capital form; the pin did not read it. |
| H3-6 | **HOLD** | bf-1006 `saltbuild EXIT=1`, no abort; exactly ONE error at **53:65**, `unsolved goals`; 0 timeout lines. The stuck goal is `some (Atom.const (Const.bits Width.w32 (BitVec.ofInt 32 (-1)))) = some (… (BitVec.ofInt 32 0))`, so the post's value pinned the return and the rewrite reached it. |
| H3-7 | **HOLD** | bf-1007 `saltbuild EXIT=1`, no abort; exactly ONE error at **75:2**, ``Tactic `assumption` failed``, with `h : ¬∀ (S : Config), …` against the goal `∀ (S : Config), …`; 0 timeout lines. The halting clause gives the negation and cannot give "v1.1.2 also never stops". |
| H3-8 | **HOLD** | `git diff --name-only --diff-filter=MDR 62da30aa^..HEAD` on the scored commit lists no file. |

## The red's dependents, as measured
Each red's `#print axioms` lines show `sorryAx` on exactly the declarations that apply the failed one. Plain: dn_total,
dn_total_D3, v2_returns_D3_total and hang_pair_D3, but not specD3 (it names none of them). Value: v2_returns_D3_total only. Hang:
hang_pair_D3 only. This matches the pin's population: one ERROR per red. The dependents elaborate against the unchanged statement
and carry the sorry only as an axiom. This is unlike bf-680, where a failed theorem printed "does not depend on any axioms".

## What this gives part 5
- **P5e's HANG clause exists:** `hang_pair_D3`. Its second half comes from `dn_total`, with no closed run of v1.1.2. P5e's CLAMP and
  BOUND clauses take the same route as `v2_returns_D3_total` at T4 and T11: `dn_total` at a closed store, the empty frame, and
  the spec decided at the point (`specD3`'s form, `decide +kernel`, [propext]).
- **The empty-frame instance is three lines:** `STU.disj_empty`, `STU.union_empty` in the WF hypothesis, and `STU.union_empty` at
  the result. Nothing in it is particular to D3.
- **Next:** row 860, part 5 (a) against the twin, P5a first (v1.1.1's spec `walk1`, generated, checked against native v1).
