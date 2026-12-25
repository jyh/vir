# RESULTS-CARES-WHOLE-X86-S12 — STATUS-vir row 801, stage S12: the whole of c-ares `ares_create_query`, typed lift, statics, a four-cap Env and the store-carrying Transfer

Scored 2026-12-06 by the 190th vir head against PREDICTIONS-CARES-WHOLE-X86-S12 (pin 76f65cf). Two logs: bf-792 and bf-793.
Two declared probes came before the pin: bf-790 and bf-791. **6 of 6 HOLD.**

## Verdict
Stages 1 and 2 of the S2B chain are PROVED for the whole of c-ares ares_create_query 1.12.0's hardened term. bf-792 was green at
the first build, and every module built in at most 10 s. What is proved:
- the typed lift, a TypingB derivation for every value of the five parameters (`wj_typedB`), whose erasure is T's term
  (`lift_tyWj`);
- C2's statics and the table bound;
- the closed instance's link to the L2 term;
- a generic four-cap `EnvRel` (`envRel_cap4`);
- `wj_value_typed`, which puts row 792's value from the program's top (`query_wj`) on the instance S2B compiles. It carries the
  STORE too: the heap region's query bytes, *bufp, *buflenp, and name unchanged.

The template's elaborator-level `rfl` did not finish its first declaration at this size in 14 min (bf-790). The split design
(LowerRetype's erasure and peels, with every fact about the closed core decided by the kernel) built the stage in 21 s of
module time.

## The predictions, scored
| id | measured | verdict |
|---|---|---|
| SB1 | The committed objects are the dry run's: `cmp` 0 for each of the five, and for the printout. | **HOLDS** |
| SB2 | bf-792 (`Brownfield.S2B.EnvWj Brownfield.S2B.TransferWj`): `saltbuild EXIT=0`. Errors 0 in both orders (`:L:C: error` 0, `^error:` 0), 0 `sorry`. Axioms: 14 declarations on [propext]; `wj_inst_eq`, `wj_link`, `wj_lowerT_link` and both fragment facts on [propext, Quot.sound]; `envRel_cap4`, `wj_compile_noovf` and `wj_value_typed` on all three. | **HOLDS** |
| SB3 | Inside SB2's EXIT=0: `ctlWj_untyped` false, `ctlWj_pair` false, `ctlWj_nostore` FALSE (the store clause is load-bearing), `ownWj_untracked` true, `ctlWj_ok2_big` false. Each value is `decide +kernel`'s, so a wrong one would have failed its declaration. | **HOLDS** |
| SB4 | 0 "deterministic timeout" and 0 "maximum recursion" in bf-792. `Built` lines: TypedWj 10 s, StaticsWj 6.4 s, EnvWj 1.0 s, TransferWj 3.8 s. Each is under the 300 s band, by 30× or more. | **HOLDS** |
| SB5 | Built after bf-792 read `EXIT=0`. bf-793 `attempts/S12WjReds.lean`: `saltbuild EXIT=1`, TWO errors (`:L:C: error` 2, `^error:` 0). **39:30**, red 1's `exact`: "Application type mismatch" at `hR`, the program's regions against `gB`. **43:224**, red 2: "unsolved goals". The goal left after the normaliser shows the caps as name, bufp, buflenp, call on the left against name, buflenp, bufp, call on the right, exactly the swap. | **HOLDS** |
| SB6 | 2 logs, bf-792 and bf-793, beside the probes bf-790 (EXIT=143, stopped) and bf-791 (EXIT=0). | **HOLDS** |

## What the stage changed in the method
- **A large term's facts are the KERNEL's, never the elaborator's.** bf-790's sample put the elaborator inside its
  definitional-equality heuristic, 27,072 frames deep, on the template's first `rfl` (an equation of two different
  computations over the body). At adler's size the same forms take seconds.
- **The split.** Parameters that sit only in top `letOp` arguments come off by definitional peels. That leaves a CLOSED core, and
  `decide +kernel` decides its facts. In this stage those facts took 10 s of module time. Links to the L2 term go by erasure
  (`lowerT ∘ retypeT = lowerT`, `lowerT ∘ raiseT = id`) and the stepper's normaliser. Neither evaluates the body.
- `eTyWj` is DEFINED in split form, not as `retypeT` of the lift. Its erasure is T's term (`lift_tyWj`), and its dispatcher is
  `retypeA`'s annotation of T's. An `eTyWj = retypeT … (WJ.eWj …)` equation is NOT proved here. That would be an equation of two
  computations over the body, which is the form bf-790 measured.
- The lemmas in S2B/LowerRetype.lean are generic and name no program.

## Limits
- `wj_compile_noovf` keeps `hsrc` (SrcInRange) open, as every template Env stage does. Stage 3 discharges it.
- The kernel's time on the core is measured only as each module's `Built` time. No per-declaration profile was taken.
- Nothing here is at x86. The closed x86 witness is row 802's.
