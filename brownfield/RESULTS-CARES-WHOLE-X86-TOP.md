# RESULTS-CARES-WHOLE-X86-TOP — STATUS-vir row 801, stage T: the TOP BRIDGE of the whole of c-ares `ares_create_query`

Scored 2026-12-06 by the 190th vir head against PREDICTIONS-CARES-WHOLE-X86-TOP (pin 767f3e4). Two logs: bf-788, bf-789.
**5 of 5 HOLD.**

## Verdict
`Brownfield.WJ.query_wj` is PROVED (bf-788, green at the first build, standard axioms): the whole of c-ares
ares_create_query 1.12.0, over T's hardened term closed by its four caps, satisfies row 792's value triple FROM THE
PROGRAM'S TOP, its five parameters converted as T converts them. Row 792's `queryW` began at the dispatcher's tag-0 state.
The red (bf-789) swaps bufp and buflenp in the instance and fails with ONE error, at the step that compares the program's
state against queryW's.

## The predictions, scored
| id | measured | verdict |
|---|---|---|
| TB1 | bf-788 `Brownfield.GreenCaresWholeJTop`: `saltbuild EXIT=0`; 0 errors in both orders (`:L:C: error` 0, `^error: …:L:C:` 0), 0 lines with "error", 0 `sorry`. Axioms: `eWj_eq` [propext]; `eWj'_eq` [propext, Quot.sound]; `query_wj` [propext, Classical.choice, Quot.sound]. The module built in 1.1 s (the log's `Built` line). | **HOLDS** |
| TB2 | `eWj'_eq` closed by `unfold eWj'; rw [eWj_eq]; vnorm FatWj_subst` (inside TB1's 0 errors). No `rfl` over the dispatcher's body was run. | **HOLDS** |
| TB3 | Both closed witnesses elaborated (inside TB1's 0 errors): query_wj's hypotheses hold at name "a" with its NUL at 1, at (dnsclass, type, id, rd) = (1, 1, 4660, 1), for max_udp_size 0 with Lc 19 and 1280 with Lc 30. | **HOLDS** |
| TB4 | Built after bf-788 read `EXIT=0`. bf-789 `attempts/GreenCaresWholeJTopRed.lean`: `saltbuild EXIT=1`; ONE error (`:L:C: error` 1, `^error:` 0), **30:138**, "Application type mismatch" at the second `rfl` of the `exact` line. The expected type shows the stepped state with `Const.cap buflenp` in bufp's slot against queryW's `sW … name bufp buflenp call`. | **HOLDS** |
| TB5 | 2 logs. | **HOLDS** |

## What changed in the method
The closed-instance equation is proved through the OPEN entry (`eWj_eq`, `rfl`, which folds the dispatcher as `FatWj` by
unfolding definitions, not by evaluating the body) and the stepper's normaliser with `FatWj_subst`. All 24 earlier
`e…'_eq` lemmas are a plain `rfl`. That evaluates the substitution over the whole dispatcher body, once per cap. The two
routes were not timed against each other: this stage ran only the new one. The module's 1.1 s is the whole file's
elaboration, witnesses included.

## Limits
- This is the L2 value triple from the top. Nothing here is at x86. The later stages of row 801 carry it down: the typed
  lift, statics, a four-cap Env, a Transfer with the store, stage 3, then G_mem with the read-back.
- The witnesses show that the hypotheses can hold. They do not run the program.
- What row 792 does not claim (CARES-WHOLE-SUMMARY "What is NOT claimed") carries over unchanged.
