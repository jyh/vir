# RESULTS-DN-S12 — STATUS-vir row 849, stage S12: musl v1.1.2 `__dn_expand`, typed lift, statics, the two-cap Env and the store-carrying Transfer from `dn_claim`

Scored 2026-12-06 by the 214th vir head against PREDICTIONS-DN-S12 (pin 7905a8b0, before any build). Three logs: bf-963 (the
probe), bf-964 (the stage), bf-965 (the reds). **7 of 7 HOLD.**
ASSUMED (B1, T's ONE-REGION rule): end and src are offsets into base's region within its length.

## Verdict
Stages 1 and 2 of the S2B chain are PROVED for musl v1.1.2's `__dn_expand` over its hardened term, green at the first build:
- the typed lift, a TypingB derivation for every value of the three parameters (`dn_typedB`), whose erasure is T's term
  (`lift_tyDn`);
- C2's statics, S2's constant-range test under `inRange` of all three parameters (`dn_ok2`), and the table bound;
- the closed instance's link to DnClaim's term `DNR.eD (DNJ.e_v2 en src space) base dest` (`dn_link`, `dn_lowerT_link`);
- the noovf instance over EnvCv's two-cap `envRel_cap2` (`dn_compile_noovf`, `hsrc` open as in every Env stage);
- `dn_value_typed`, which puts row 846's `dn_claim` on the instance S2B compiles, VALUE AND STORE: the result is DnClaim's
  value as `bits 32`, base is unchanged, and dest holds the spec's cells over its old contents. It goes through ONE bridge,
  `dn_claim_x`, DnClaim at explicit binders, generated from DnClaim's own text.

**The one new thing, the constant-irrelevance family (Brownfield/S2B/ConstIrr.lean, generic, names no program), carried it.**
T's ONE-REGION offsets `end` and `src` enter PLAIN, as integer constants inside the dispatcher's tuple, so row 801's split design
left the core with free variables: the probe's R1 states that design's check at a free en, src and the kernel's decision
procedure refuses it ("Expected type must not contain free variables"). The family moves the core to its closed twin (the
tuple's integer constants zeroed): the checker, wfB, fnOk and the lowering's table are the twin's, and S2's range test is the
twin's AND `inRange` of each constant zeroed. G1, R1's statement, is green from the twin's kernel fact through the family.

## The predictions, scored
| id | measured | verdict |
|---|---|---|
| DS1 | The six generated objects and the printout `cmp` 0 against the dry run (measured before the pin, recorded in it). | **HOLDS** |
| DS2 | bf-963 (`attempts/DnS12Probe.lean`): `saltbuild EXIT=1`, ONE error (`:L:C: error` 1, `^error:` 0) at **62:113**, R1 `r1_free`: "Expected type must not contain free variables", with the hint to use `+revert`. 0 `sorry`. ConstIrr built on the way (3.1 s): its 17 axiom lines and the probe's 5 (dnState_zero, P1, P4, P5, G1) are each within the three; across the whole log, 261 axiom lines read 165 `[propext, Classical.choice, Quot.sound]`, 14 `[propext, Quot.sound]`, 82 `[propext]`. | **HOLDS** |
| DS3 | bf-964 (`Brownfield.S2B.EnvDn Brownfield.S2B.TransferDn`): `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`. 27 axiom lines in the four modules (TypedDn 11, StaticsDn 10, EnvDn 1, TransferDn 5): 18 `[propext]`, 6 `[propext, Quot.sound]`, 3 on all three (`dn_compile_noovf`, `dn_value_typed` among them). | **HOLDS** |
| DS4 | Inside DS2's and DS3's builds, each a `decide +kernel` that would have failed its declaration on a wrong value: `fx_check_big` true, `fx_ok2_big` false; `ctlDn_untyped`, `ctlDn_pair` false; `ctlDn_nostore` FALSE (the store clause is load-bearing); `ownDn_untracked` TRUE; `ctlDn_ok2_big` (space = 2^63) and **`ctlDn_ok2_bigPlain` (en = 2^63) false: a plain parameter's range test is the compiler's.** | **HOLDS** |
| DS5 | 0 "deterministic timeout" and 0 "maximum recursion" in bf-963 and bf-964. `Built`: ConstIrr 3.1 s, TypedDn 3.6 s, StaticsDn 3.7 s, EnvDn 1.6 s, TransferDn 2.8 s, each under 300 s by 80× or more. | **HOLDS** |
| DS6 | bf-965 (`attempts/S12DnReds.lean`), built after bf-964 read EXIT=0: `saltbuild EXIT=1`, THREE errors (`:L:C: error` 3, `^error:` 0). **36:30** red 1: "Application type mismatch" at `hR`, whose type holds `dnPut dest (DNS.dnSpec …).2 gd` against the claimed `gd`. **41:140** red 2: "unsolved goals"; the goal holds the caps as base, dest on one side and dest, base on the other, the swap. **47:74** red 3: "`decide` proved that the proposition `Tm.ok2 (fxIrr (2 ^ 63)) = Tm.ok2 (fxIrr 0)` is false". | **HOLDS** |
| DS7 | 3 logs: bf-963, bf-964, bf-965. The price's S12 range was 3–7 (PRICE-MUSL-DN-X86 §3). | **HOLDS** |

## Found on the way (not predictions)
- Two linter warnings, no error: ConstIrr.lean:169, `checkT_app_irr`'s second `first` alternative "is never executed" (the
  first, `simp only [S2BS.checkT]; rw [hfun]`, closed the goal; the fallback is dead code); StaticsDn.lean:31, `Bool.true_and`
  is an unused simp argument in `dn_ok2`. Both files are pinned objects and are left as built.
- bf-963's log carries the imported modules' axiom lines as well as the probe's (the 261 above; whether each import was built or
  replayed I did not separate); the counts for this stage's own declarations are the per-file ones.

## What the stage changed in the method
- **A parameter that enters plain is not a reason to leave the split design.** The kernel still decides one closed core; the
  family is the peel for a tuple constant, and it is generic: any later B1 term whose offsets enter the tuple uses it as is.
- **The red came first by construction:** the probe's R1 is the c-ares design's own form on this term, and its refusal is the
  reason for the family; G1, the same statement, is the family's first use.
- The family's one non-trivial member is S2's range test. A control on the plain parameter (`ctlDn_ok2_bigPlain`) shows the
  compiler still refuses an out-of-range offset, so the `inRange en`, `inRange src` hypotheses are not decoration.

## Limits
- `dn_compile_noovf` keeps `hsrc` (SrcInRange) open; stage 3 discharges it (32 blocks, the planner first).
- `Triple` is fault freedom plus partial correctness; B1 is assumed; MsgLen is a hypothesis (row 846's limits).
- The kernel's time on the core is measured only as each module's `Built` time.
- Nothing here is at x86. Next: stage 3, then X1/X2, the witness at D4 and the walk (PRICE-MUSL-DN-X86 §3).
