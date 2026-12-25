# RESULTS — STATUS-vir row 760: the HARDENED `p1_value_needs_domain` (pinned dfcc20d)

Scored by the 181st vir head on local branch `brownfield-layer`. The order: the probe bf-657 and the pin with
tools/mk_needs_domain_j.py (dfcc20d); the object, the red and both logs (92f6b75).

**Over the hardened cap-var instance, the no-bug clause is still necessary.** `p1_value_needs_domain_j`: row 756's hardened p1
value statement without the no-bug clause (`P1ValueNoBugClauseJ`, with `hbyte`) is FALSE. V2 (`\` NUL `x` NUL `AAAA` NUL, every
cell a byte, so `hbyte` holds) meets every other hypothesis, and the run of `lowerT (eUpj' …)` sticks at the plain refutation's own
probe (user_args[4], one past its four cells: the write), first at fuel 357 (bf-657; the `_mcj` term at 297, the plain term's
252 per RJ-1). So `unesc_item5_j`'s domain is not decoration over the term it is about, as `p1_value_needs_domain` showed for the
plain term.

| id | measured | verdict |
|---|---|---|
| NJ1 | Brownfield/NeedsDomainJ.lean is the dry run byte for byte (`cmp`, rc 0; 100 lines). | **HOLDS** |
| NJ2 | bf-658: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry` (case-insensitive), 0 warnings naming NeedsDomainJ.lean (`Built Brownfield.NeedsDomainJ (4.7s)`, the kernel's `decide` included); `p1_refuted_V2cvj`, `p1_value_needs_domain_j` on [propext, Classical.choice, Quot.sound], as pinned; `refute_of_stuck_e` and `p1V2cvj` on the same three (pinned as a subset; read here). | **HOLDS** |
| NJ3 | bf-659 (audit of attempts/NeedsDomainJMutF.lean: fuel 500 → 356 at :54 and :60, `' 500 '` 2 → 0): `saltbuild EXIT=1`, **ONE error, at :55:2** (`Tactic decide proved that the proposition … is false`), as pinned; `p1V2cvj`, `p1_refuted_V2cvj`, `p1_value_needs_domain_j` read `sorryAx`; `refute_of_stuck_e` does not. | **HOLDS** |
| NJ4 | 3 logs (bf-657 probe, bf-658, bf-659) against the bound 4, all at P2. `git diff --name-only --diff-filter=MDR dfcc20d^..HEAD -- '*.lean' brownfield/tools/` lists 0 (control: `--diff-filter=A` lists 4: the tool, the probe, the object, the red). | **HOLDS** |

**4 of 4 HOLD.**

## What it says, and what it does not
- The red at 356 and the green at 500 bracket the probe's boundary from one side: the run is NOT stuck at the probe by step 356
  (the kernel's `decide` says so), and is at 500; the probe's 357 is `List.find?`'s reading, not a kernel fact.
- `refute_of_stuck_e` is generic (any `e : Tm₂`, any precondition): RefuteUnesc's `refute_of_stuck` with T's code family and its
  lift equation removed, the S1 run read off `lowerT e` (RefuteCrc32Cv's route). Its proof is the source's, under seven printed
  replacements; it is the first stuck-refutation lemma here that does not need a T code family.
- The fault witness is V2 only (the plain needs-domain theorem's own); V1 over `eUpj'` was not probed.
- Before the pin, the first dry run left the `hbyte` premise bare in `P1ValueNoBugClauseJ`, so its `∀ j` would have scoped over
  the Triple (a different, weaker statement); caught by reading the dry file, fixed in the generator (parenthesised).
