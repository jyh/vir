# RESULTS — STATUS-vir row 705, stage 4: p1's value through the x86 edge, by G (PREDICTIONS-SUDO-P1-X86, pinned e1e5b6d)

Scored by the 168th vir head on local branch `brownfield-layer`. The order:
1. the pin, with tools/mk_unesc_p1_x86.py, conditional on stages 0b–3 (e1e5b6d);
2. X86Up and the red X86UpMutE, written once by the tool, committed before any build (c05a83d);
3. bf-408 (green), then bf-409 (the red).

The condition was met before bf-408 ran: its chain started it only after bf-407 (stage 3) read `saltbuild EXIT=0`, and stages
0b–2 had (RESULTS-SUDO-P1-CV, -TYPED, -STATICS, -SRC).

**`Brownfield.S2BX.unesc_p1_x86_value` is PROVED at the first build** (bf-408: `saltbuild EXIT=0`, 0 errors in both orders, no
`sorry`; X86Up 3.3 s), on `[propext, Classical.choice, Quot.sound]`.
- Every terminating source run of p1's typed instance (sudo 1.9.5p1's VULNERABLE unescape loop over k packed arguments) is matched,
  at some x86 step count, by an x86 state R3-related to a word run that ends `done` with words VRel-related at `prod tbool tint` to
  user_args itself (`pair (bool true) (int 0)`), or by S3's resource exit: on row 704's domain (no argument hits the bug, and the
  joined output fits D), with the x86-layout hypotheses as parameters.
- `#stmt_id S3.B.G.compile_x86_noovf Brownfield.S2BX.unesc_p1_x86_value` logs **IDENTICAL (the allowance fired 1 time(s))**.

## Scored
| id | measured | verdict |
|---|---|---|
| PX1 | `up_noFaultPV` is green on the three axioms: D6's uv_noFaultP proof text with the triple changed to the VALUE triple and its hypotheses to the value's. | **HOLDS** |
| PX2 | `unesc_p1_x86_value` is green on the three axioms: ONE application of G and ONE rewrite by `up_value_typed`. No S3 or chain lemma is new. | **HOLDS** |
| PX3 | STMT-ID: IDENTICAL, allowance 1. | **HOLDS** |
| PX4 | X86Up is 90 lines. **1 build to green** (≤ 2), 2 with the red (≤ 3), `ticket P2`, on committed sources. 0 edits to existing files; one commit of the generated file (c05a83d). | **HOLDS** |
| PX5 | bf-409 (attempts/X86UpMutE.lean, line 79: `envRel_cap2 huR hfR`) gave `saltbuild EXIT=1` with **ONE error**, "Application type mismatch" at **:79:32**, the swapped argument. There is **no** "unsolved goals" at :75:96. up_noFaultPV has 0 errors; the audit shows `sorryAx` in unesc_p1_x86_value only, and STMT-ID still reads IDENTICAL (the statement is unchanged). | **MISSED: two errors pinned, one measured.** The site of the one that fired HOLDS. |

## What PX5's miss says
The two-error rule (row 585's SX5; D6's bf-280) was measured on an untyped `have h0 := f … (bad arg) …` followed by more tactics.
Here the same swap sits in an untyped `obtain ⟨mm, h⟩ := G … (bad arg) …`, and Lean reports only the argument's mismatch. The pin
named this as a shape the rule had never been measured on, and said a one-error result would be the finding. It is: **the
"unsolved goals" companion error is not a property of a failed argument; it depends on the tactic that holds the term.** A red
pinned on `obtain` predicts one error.

## Reading
- **G at a fifth instance, and the first VULNERABLE one.** p1 has no safety triple: row 704 proved its value, whose first conjunct is
  the no-fault half, and on the domain that conjunct supplies G's NoFaultP (m2's mv_noFaultPV did the same for a value triple).
- The x86 claim is p1's RETURN on the domain, as PRICE-SUDO-ITEM5-X86 said it could be: no x86 theorem here carries a region's
  contents.
**Next:** item 5 at x86 (PREDICTIONS-SUDO-P1-ITEM5-X86; bf-410, bf-411), unblocked by this green.
