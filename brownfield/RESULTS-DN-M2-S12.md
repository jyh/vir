# RESULTS-DN-M2-S12 — STATUS-vir row 873, stage S12: the agent-written musl fix M2 `__dn_expand`, typed lift, statics, the two-cap Env and the store-carrying Transfer from `dnM2_claim`, at any fuel and TOTAL

Scored 2026-12-07 by the 234th vir head against PREDICTIONS-DN-M2-S12 (pin d3aaba89, before any build). Two logs: bf-1028 (the
stage), bf-1029 (the reds). **7 of 7 HOLD.**
ASSUMED (B1, T's ONE-REGION rule): end and src are offsets into base's region within its length.

## Verdict
Stages 1 and 2 of the S2B chain are PROVED for M2's `__dn_expand` over its hardened term, green at the first build:
- the typed lift, a TypingB derivation for every value of the three parameters (`dnM2_typedB`), whose erasure is T's term
  (`lift_tyDnM2`);
- C2's statics, S2's constant-range test under `inRange` of all three parameters (`dnM2_ok2`), and the table bound;
- the closed instance's link to DnClaimM2H's term `DNR.eD (DNV.M2.e_m2 en src space) base dest` (`dnM2_link`,
  `dnM2_lowerT_link`);
- the noovf instance over EnvCv's two-cap `envRel_cap2` (`dnM2_compile_noovf`, `hsrc` open as in every Env stage);
- **`dnM2_value_typed`**, which puts row 865's `dnM2_claim` on the instance S2B compiles, VALUE AND STORE, at every fuel `n` at
  which M2's spec returns `r`: the result is `r.1` as `bits 32`, base is unchanged, and dest holds `r.2`'s cells over its old
  contents. It goes through ONE bridge, `dnM2_claim_x`, DnClaimM2H at explicit binders, **its `.1`**: the partial half of the
  TripleH, with nothing written to unfold `TripleH`.
- **`dnM2_value_typed_total`**, the TOTAL form from `dnM2_total`: on B1, dest's size, the message bound and base's bytes alone,
  M2's spec returns some `r` at `DNS.dnBoundM2 src space`, and every returning run of the typed instance returns `r`'s value and
  leaves `r`'s cells.

**The price's first "what would show this page wrong" is answered NO:** S12's Transfer needed nothing beyond `dnM2_total.1`
(PRICE-MUSL-M2-X86; here through `dnM2_claim`, of which `dnM2_total` is the fuel-`dnBoundM2` instance).

## The predictions, scored
| id | measured | verdict |
|---|---|---|
| DM1 | The five generated objects and the printout `cmp` 0 against the dry run (measured before the pin, recorded in it). | **HOLDS** |
| DM2 | bf-1028 (`Brownfield.S2B.EnvDnM2 Brownfield.S2B.TransferDnM2`): `saltbuild EXIT=0`, 0 errors in both orders (`:L:C: error` 0, `^error:` 0), 0 `sorry`. 28 axiom lines for this stage's declarations: 18 `[propext]`, 6 `[propext, Quot.sound]`, 4 `[propext, Classical.choice, Quot.sound]`; `dnM2_value_typed` and `dnM2_value_typed_total` both on the three. | **HOLDS** |
| DM3 | The six controls are `decide +kernel` declarations inside bf-1028, each with its axiom line printed: `ctlDnM2_untyped`, `ctlDnM2_pair`, **`ctlDnM2_nostore`** false; `ownDnM2_untracked` true; `ctlDnM2_ok2_big` (space = 2^63) and `ctlDnM2_ok2_bigPlain` (en = 2^63) false. A wrong value would have failed its declaration and the EXIT. | **HOLDS** |
| DM4 | Inside bf-1028's EXIT=0: `dnM2_claim_x` elaborated as `(DNV.M2.dnM2_claim …).1` with no unfolding written; `dnM2_value_typed_total` closed by the one `obtain ⟨r, hSpec, -⟩` from `dnM2_total` and the any-fuel theorem at `(DNS.dnBoundM2 src space)`. | **HOLDS** |
| DM5 | 0 "deterministic timeout" and 0 "maximum recursion" in bf-1028. `Built`: TypedDnM2 5.9 s, StaticsDnM2 2.3 s, EnvDnM2 1.0 s, TransferDnM2 1.8 s, each under 300 s by 50× or more. | **HOLDS** |
| DM6 | bf-1029 (`attempts/S12DnM2Reds.lean`), built after bf-1028 read EXIT=0: `saltbuild EXIT=1`, THREE errors (`:L:C: error` 3, `^error:` 0), 0 `sorry`. **38:30** red 1: "Application type mismatch" at `hR`, whose type holds `dnPut dest r.2 gd` against the claimed `gd`. **43:145** red 2: "unsolved goals"; the goal holds the caps as base, dest on one side and dest, base on the other. **50:142** red 3: "unsolved goals"; the goal holds `DNV.M2.FatDnM2` on one side and `DNV.FatDn` on the other, the caps in one order on both. | **HOLDS** |
| DM7 | 2 logs: bf-1028, bf-1029. The price's S12 range was 2–4; v1.1.2's S12 spent 3 (its probe included). | **HOLDS** |

## Found on the way (not predictions)
- One linter warning in this stage's modules, no error: StaticsDnM2.lean:31:40, an unused simp argument in `dnM2_ok2`, the same
  line and kind as v1.1.2's StaticsDn.lean:31 (RESULTS-DN-S12). The file is a pinned object and is left as built.
- The generator's capture refusal (PREDICTIONS §1) was redded backwards before the pin; at bf-1028 the proof's local `kI` and the
  fuel `n` are distinct and the bridge type-checks against `hSpec` at the fuel the claim names.

## What the stage changed in the method
- **A TripleH claim transfers by its `.1`.** M2 is the first `TripleH` claim taken onto S2B's typed instance (no file under
  Brownfield/S2B named `TripleH` before this stage: `git grep` at the pin's parent, 0 files); the partial half is exactly what S1's converse consumes, so the transfer is unchanged and the TOTAL form is a
  corollary that only names the fuel.
- **A port that adds binders owes a capture check.** v1.1.2's proof text named a local `n`; M2's claim added a binder `n`. The
  generator now refuses the shape (a seat card, the second instance).

## Limits
- `dnM2_compile_noovf` keeps `hsrc` (SrcInRange) open; stage 3 discharges it (28 blocks, row 874; RE-PRICE there).
- `Triple` is fault freedom plus partial correctness: the TYPED instance's halting is not carried (DnTotalM2H's halting half is
  about the L2 term); B1 is assumed; MsgLen is a hypothesis (row 865's limits).
- The kernel's time on the core is measured only as each module's `Built` time.
- Nothing here is at x86. Next: stage 3, then X1/X2, the witness (D4 re-read against `dnBoundM2` first) and the walk (rows
  874–877).
