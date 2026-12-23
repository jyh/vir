# PREDICTIONS-CARES-WHOLE-X86-S12 — STATUS-vir row 801, stage S12: the whole of c-ares `ares_create_query`, typed lift, statics, a four-cap Env and the store-carrying Transfer (pinned before the builds)

Written 2026-12-06 by the 190th vir head on local branch `brownfield-layer`. **Pinned BEFORE bf-792 and bf-793.** The objects
are committed with this file. The stage is row 801's second (PRICE-CARES-WHOLE-X86 §4 option M: "typed + statics + four-cap Env +
Transfer").

## Measured before the pin (two declared probes)
- **bf-790: the template does not scale.** attempts/CaresWholeS12HbProbe.lean took TypedAvj's, StaticsAvj's and TransferAvj's
  forms, re-aimed at the whole, each declaration under `#count_heartbeats in` (elaboration only, `debug.skipKernelTC`). The
  FIRST declaration, the typed lift's `lowerT (eTyWj …) = tl_cares_whole_mcvj … := rfl`, had not finished elaborating after
  14 min (one core at 99 %, 2.2 GB). A `sample` of the process showed it inside the elaborator's definitional-equality check,
  `lean_is_expr_def_eq` 27,072 frames deep and dominated by `checkpointDefEq … tryHeuristic`. I stopped it (EXIT=143). It
  printed no count. At adler's size (56,480 B) the same forms built in 6.6 to 10 s per module. The whole is 323,692 B.
- **bf-791: the generic lemmas.** Brownfield/S2B/LowerRetype.lean was green at its first build (1.3 s; each lemma on
  `[propext]`). It holds the erasure lemmas `lowerT (retypeT fx Γ e) = lowerT e` and `lowerT (raiseT c) = c`, each by
  structural induction with its Atom and List twins, plus five definitional PEELS of an `ofInt` letOp of an integer constant:
  for TypedS's checker (`cases` on the width), `Tm.wfB`, `Tm.fnOk`, `Tm.ok2`, and `lower2T`'s table.

## The design (tools/mk_cares_whole_s12.py's docstring; logs/mk-cares-whole-s12.out)
`eTyWj` is DEFINED as T's entry (splice_entry.py's text) with each `ofInt` letOp annotated by its width. The app into the
dispatcher is replaced by the closed core `wjCore = .app wjFix wjState`:
- `wjFix` is T's dispatcher re-annotated by `retypeA` (TypedAvj's annotation at the fix);
- `wjState` is T's initial tuple.

Every fact about the core is decided by the KERNEL (`decide +kernel`): the checker, wfB, fnOk, ok2, the table bound, and wfB
and fnOk of both fix atoms. The five parameters are taken off by the peels (`rw`, then `exact` of the core's fact). Every link
to the L2 term goes by one of two routes:
- the closed instance's normal form (`wj_inst_eq`, by the stepper's normaliser with `wjFix_subst`);
- erasure (`wjFix_lower`, `FatWj_lower`, `wjFix_round`).

No declaration asks the elaborator to evaluate the body. No `maxHeartbeats` option appears in the four modules (grep 0 each).
Regeneration into a scratch directory: the five objects and the printout `cmp` 0.

## The objects
`Brownfield/S2B/TypedWj.lean` (120 lines), `StaticsWj.lean` (75), `EnvWj.lean` (44: a generic `envRel_cap4`, EnvCv's
`envRel_cap2` with four conses, and `wj_compile_noovf`), `TransferWj.lean` (76: `wj_lowerT_link`, both fragment facts,
`wj_value_typed`). `wj_value_typed`'s hypotheses are query_wj's verbatim (8 names, passed in order). Its post is PostW's region
conjunction with query_wj's three contents filled in, VALUE AND STORE.

The reds, `attempts/S12WjReds.lean` (47 lines). Each is a green theorem's text whole with one edit, and each differs from its
source in exactly two lines (`diff`):
1. `wj_value_typed_oldB`: bufp's region is claimed to hold its OLD contents `gB`, where the program writes query's tag.
2. `wj_link_capswap`: the link to `WJ.eWj'` with bufp and buflenp swapped in its arguments.

## Predictions
| id | prediction |
|---|---|
| SB1 | The five committed objects are byte-equal to the dry run (measured above). |
| SB2 | bf-792, targets `Brownfield.S2B.EnvWj Brownfield.S2B.TransferWj` (TypedWj and StaticsWj built on the way): `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`. Every printed axiom set is a subset of `[propext, Classical.choice, Quot.sound]`. |
| SB3 | The controls, inside SB2's EXIT=0 (a wrong value fails its `decide`): `ctlWj_untyped` false; `ctlWj_pair` false; `ctlWj_nostore` FALSE, because the whole stores, so crc32's store-refusing checker refuses it; `ownWj_untracked` TRUE; `ctlWj_ok2_big` false. |
| SB4 | Size: no "deterministic timeout" and no "maximum recursion" in bf-792. Each of the four modules' `Built` line reads under 300 s. Basis: the kernel decided wfB, fnOk and ok2 of the untyped whole in a 2.0 s module (CaresWholeWjProbe). The checker and `retypeA` do more per node, so the band is wide. |
| SB5 | The reds are built ONLY after bf-792 reads `EXIT=0`. bf-793 `attempts/S12WjReds.lean`: `saltbuild EXIT=1`, exactly TWO errors in both orders. Red 1 errs on **line 39** (its last `exact`, the regions against `gB`). Red 2 errs within **lines 42–45**: the normaliser leaves the two cap slots unequal. |
| SB6 | 2 logs (bf-792, bf-793), beside the two declared probes above. |

## What would show the design wrong
- A `decide +kernel` on the core that the kernel cannot finish: a deep-recursion abort or a timeout in SB4. The core facts
  are the whole body, evaluated once each.
- A peel that does not fire because the generated annotation is not the peel lemma's syntactic pattern. That would be a
  "motive" or "did not find instance" error at a `rw`.
- `wj_inst_eq` not closing because the normaliser leaves a substitution under `wjFix` that `wjFix_subst` does not match.

## Not in this stage
Stage 3 (SrcInRange over 56 blocks, b46/b51 cut), the stage-3 transfer to the typed instance, and x86 by G_mem with the
read-back. `wj_compile_noovf` keeps `hsrc` open, exactly as the template's Env stages do.
