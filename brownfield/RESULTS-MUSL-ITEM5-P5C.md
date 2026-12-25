# RESULTS-MUSL-ITEM5-P5C — STATUS-vir row 860, P5c: musl v1.1.1's value, TOTAL, on its own hypotheses — SCORED

Scored 2026-12-07 by the 227th vir head on local branch `brownfield-layer`, against PREDICTIONS-MUSL-ITEM5-P5C (pin e0bed596).
**6 of 9 HOLD, 1 PART, 2 FALSE.** Both green files are green and the four controls red exactly as pinned; the two FALSE rows
are one slip: the pinned text of `sDn1` (a hand-typed 15-element tuple) was one `)` short, so the first build (bf-1013) was a
parse error, and the log ids after it moved by one.

## What is now proved (Lean, `saltbuild EXIT=0`, axioms within [propext, Classical.choice, Quot.sound])
`Brownfield.DNV.One.dn1_claim : DnClaim1H`: for every base region of bytes holding a message (B1, end ≤ 65,535), every dest
region of exactly `space` cells (an i32 ≥ 0), and every fuel n and r with `dnSpec1 … n = some r` (v1.1.1's spec ENDS within n
iterations with r) and `dnFitsS1 … n` (every label it copies within them keeps |out| + b + 1 ≤ space), musl v1.1.1's closed
hardened term satisfies `TripleH` with `PostDn … r`: it does not fault, every return meets the post, and it RETURNS. Witnessed at
D2 (census T6) and D4 (census P092), every hypothesis decided by the kernel. The walk (`walk6`) is by induction on `walk1`'s own
fuel; the END hypothesis is the measure.

## The logs
| log | command | outcome |
|---|---|---|
| bf-1013 | `PRIO=P1 ./logged-build.sh bf-1013 Brownfield.GreenDn1H` | `saltbuild EXIT=1` (line 1541): `GreenDn1H.lean:46:91: unexpected token '/--'; expected ')', ',' or ':'`, the only error. `sDn1`'s body had 50 `(` and 49 `)` (counted by `tr`). One home path (the failed build's LEAN_PATH trace), redacted by the card's sed before the add. |
| bf-1014 | `… bf-1014 Brownfield.GreenDn1H` (after adding the one `)`) | `saltbuild EXIT=0` (line 1536); `⚠ [873/873] Built Brownfield.GreenDn1H (5.3s)` (line 1500); 0 errors in both orders, 0 lines with `error`, 0 `sorry`, 0 home paths; 16 axiom lines. The ⚠ is linter notes, among them `u21`'s `<;> first \| rfl \| (congr 1; decide)` (v1.1.2's `d23` text, copied). |
| bf-1015 | `… bf-1015 Brownfield.GreenDn1H2` | `saltbuild EXIT=0` (line 1543); `ℹ [875/875] Built Brownfield.GreenDn1H2 (1.7s)` (line 1535); 0 errors in both orders, 0 `sorry`, 0 home paths; 6 axiom lines. Green at its first build. |
| bf-1016 | `… bf-1016 attempts/Dn1CRed.lean` | `saltbuild EXIT=1` (line 1614), no abort; exactly 4 errors (log lines 1544, 1574, 1604, 1609), 4 lines with `error` in all: `103:36` and `231:36` `omega could not prove the goal`; `268:41` and `272:49` ``Tactic `decide` proved that the proposition`` … `is false`, R1's naming `dnFitsS1 … DNW.msgD1 …`, R2's `DNS.dnSpec1 … DNW.msgD3 …`. 0 home paths. |

## Scores
| id | score | evidence |
|---|---|---|
| P5C-1 | **FALSE** | bf-1013 is `EXIT=1`, a parse error in `sDn1`. The object went green at bf-1014 with one character added (`git diff e0bed596 -- brownfield/Brownfield/GreenDn1H.lean`: one line, one `)`). |
| P5C-2 | HOLD (log id +1) | GreenDn1H2's first build is green: bf-1015 (the pin named it bf-1014, which P5C-1's repair took), with its `Built` line, 0 errors, 0 `sorry`, 0 home paths. |
| P5C-3 | HOLD | 16 axiom lines from `Brownfield/GreenDn1H.lean:` (bf-1014) and 6 from `Brownfield/GreenDn1H2.lean:` (bf-1015), each `depends on axioms:` over a subset of the three or `does not depend on any axioms` (`someEq`); no `sorryAx`. `dn1_chain` and `eDn1_eq` read [propext]; `slt32`, `slt256` [propext, Quot.sound]; every TripleH lemma all three. |
| P5C-4 | **FALSE** | The failure was not in a proof and not at a listed site: it was a syntax slip in a DEFINITION's text, the tuple I typed by hand where the generator form (S1b's `sDn`, generated) would have counted the parens. No proof step failed in either file. |
| P5C-5 | HOLD (log id +1) | bf-1016 (pinned as bf-1015): `EXIT=1`, no abort, exactly 4 errors by both orders and by plain `grep -c error`, at lines 103, 231, 268 and 272, with the pinned needles. |
| P5C-6 | HOLD | No other site reds: M1's and M2's every other step closes as in the green `walk6`. |
| P5C-7 | HOLD | `walk6`'s hypotheses are the ranges (Bytes, en ≤ Lb, MsgLen, 0 ≤ src, 0 ≤ cap ≤ 256), `room ≤ Ld`, the per-step state facts and END and COPY; no bound on \|out\| and no relation of cap to space. The induction is on `walk1`'s fuel (the price's risk line did not occur). New block texts: `u16`, `u0`, `u1`, `u2` (and helpers `someEq`, `slt32`, `slt256`, `c256_eq`); every other block lemma is v1.1.2's text under the map. |
| P5C-8 | PART | Lines HOLD: 731 by `grep -c ''` (473 + 258; the repair added a character, not a line), within 700–1,100. Logs: 4 (bf-1013 to bf-1016), not the 3 the row predicted conditionally on P5C-1, which failed; within the price's 7–13. |
| P5C-9 | HOLD | `git diff --name-only --diff-filter=MDR e0bed596^..HEAD` lists nothing (the repaired file was ADDED in that range). `tools/mk_dn1_c.py --check`: `entry cmp 0`; `--red-check`: `red cmp 0`; open_census 0 findings at the pin. |

## Findings
- **P5C-F1 (the slip).** A hand-typed nested term (`sDn1`, 14 `.pair`s) was pinned without a paren count. S1b generated its
  `sDn` with tools/mk_dn_s1b.py; I typed v1.1.1's. The fix is mechanical and the build caught it in 13 s, but the pin was
  wrong. Counting by `tr -cd '(' | wc -c` before the pin would have caught it.
- **P5C-F2 (the measure).** v1.1.1 has no counter, and the term's loop has no measure of its own; the spec's fuel supplies it.
  Each step of `walk6` unfolds `walk1` once and the term runs one trip; the base case is `walk1 … 0 … = none`, contradicted
  by the END hypothesis. A total statement for a counterless loop costs nothing beyond `TripleH`'s rules (H1).
- **P5C-F3 (the overflow as a proof obligation).** M2 states the copy clause against v1.1.1's own test (b + 1 ≤ cap, cap the
  clamped space, never shrinking): the proof fails exactly at the copy loop's bound `D ≤ Ld`. The bug is the gap between the
  test the code makes and the obligation the store needs; P5c's `dnFitsS1` is that obligation, as a hypothesis.

## LIMITS
- The claim is on v1.1.1's OWN hypotheses; P5d meets them in v1.1.2's domain (P5b's `dnSpec1_dom_unique`; `fits1` monotone
  in the room). P5e then shows each clause necessary.
- Witnesses at D2 and D4 only; the controls R1, R2 decide one store and one fuel each.
- L2 only.

**ADDENDUM (2026-12-07, the 228th head):** P5d met the claim's hypotheses with `dnSpec1_dom` (at r := `dnSpec …`) and
`fits1_room_mono`; P5b's `dnSpec1_dom_unique`, named at line 49, was not needed (RESULTS-MUSL-ITEM5-P5D, its FINDING).
