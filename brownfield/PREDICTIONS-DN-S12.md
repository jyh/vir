# PREDICTIONS-DN-S12 — STATUS-vir row 849, stage S12: musl v1.1.2 `__dn_expand`, typed lift, statics, the two-cap Env and the store-carrying Transfer from `dn_claim` (pinned before any build)

Written 2026-12-06 by the 214th vir head on local branch `brownfield-layer`. **Pinned BEFORE bf-963, bf-964 and bf-965; no build ran
this head before the pin.** The objects are committed with this file. The stage is PRICE-MUSL-DN-X86 §3's S12 (3–7 logs, an
estimate) and its §4 recommendation: the constant-irrelevance family first, red first.
ASSUMED (B1, T's ONE-REGION rule) in every result below: end and src are offsets into base's region within its length.

## Why the c-ares design does not carry over as it stands
Row 801's split design (RESULTS-CARES-WHOLE-X86-S12) decides the CLOSED core `.app fix state` by `decide +kernel` and takes each
parameter off by a peel of an `ofInt` letOp. In dn_v2_j, `end` and `src` enter PLAIN, as `.const (.int …)` inside the initial
tuple (PRICE-MUSL-DN-X86 §1, tools/dn_x86_census.py), so the core holds two free variables and the kernel's decision procedure
refuses it. The probe's R1 states that refusal as a red.

## The family (Brownfield/S2B/ConstIrr.lean, HAND-WRITTEN, generic: names no program)
`zeroInts` zeroes every integer constant of a tuple (it descends through `pair` only); `intsInRange` is the compiler's range test
(`inRange`, S2's C4) of the same constants. By structural recursion on the atom:
- `checkA_zeroInts`, `wfB_zeroInts`, `fnOk_zeroInts`, `lower2A_zeroInts_snd`: TypedS's checker, C2's two tests and the lowering's
  TABLE never read an integer constant's value;
- `ok2_zeroInts`: S2's range test does, so `Atom.ok2 a = (Atom.ok2 (zeroInts a) && intsInRange a)`.
At an application, through a hypothesis `zeroInts a = a0`: `checkT_app_irr`, `wfB_app_irr`, `fnOk_app_irr`, `lower2T_app_irr_snd`
(equal to the twin's) and `ok2_app_irr` (the twin's AND `intsInRange a`). The lowering's CODE is not claimed: the constant's word
moves (`.imm [BitVec.ofInt 64 n]`). A fixture (`fxIrr x`, the identity on a pair applied to `(x, 0)`) carries the family for every
x, and two controls: the checker ACCEPTS it at x = 2^63 (`fx_check_big`), S2's test REFUSES it there (`fx_ok2_big`).

## The design (tools/mk_dn_s12.py's docstring; logs/mk-dn-s12.out)
`eTyDn en src space` is T's entry (splice_entry.py's text) with its `ofInt` letOp annotated by its width and the app into the
dispatcher replaced by `.app dnFix (dnState en src)`. `dnFix` is T's dispatcher re-annotated by `retypeA`; `dnState` is T's
initial tuple, holding `en` and `src`; `dnCore := .app dnFix (dnState 0 0)` is the closed twin, and `dnState_zero` (by `rfl`)
names it. Every fact about `dnCore` is decided by the KERNEL: the checker, wfB, fnOk, ok2, the table bound (and wfB, fnOk of both
fix atoms). `space` comes off by LowerRetype's peel, `en` and `src` by the family; `dn_ok2` therefore takes `inRange en`,
`inRange src` and `inRange space`. Links to the L2 term: the closed instance's normal form (`dn_inst_eq`, the normaliser with
`dnFix_subst`) and erasure (`dnFix_lower`, `FatDn_lower`, `dnFix_round`), with GreenDnJ4's `eDn_eq`. The Transfer is from
`DNV.dn_claim : DnClaim`, a `def … : Prop := ∀ …`, through ONE bridge with explicit binders, `dn_claim_x`, generated from
DnClaim's own text (binders, four hypotheses named by their heads, precondition, instance, post). The Env is EnvCv's generic
`envRel_cap2` (two caps, Γ₀'s order `[dest, base]`). The opened DNV names (B1 Bytes MsgLen PostDn SpaceOK dnPut msgOf) are the DNV
definitions the generated statements use, computed by the generator. No declaration asks the elaborator to evaluate the body.

## The objects
`Brownfield/S2B/ConstIrr.lean` (hand-written), and, generated: `Brownfield/S2B/TypedDn.lean` (125 lines), `StaticsDn.lean` (91),
`EnvDn.lean` (32), `TransferDn.lean` (80), `attempts/DnS12Probe.lean` (74), `attempts/S12DnReds.lean` (49).
**Measured before the pin:** a dry run into a scratch directory and the run in this tree are byte-equal (`cmp` 0 for the six
generated files and for the printout). tools/open_census.py over the seven files: **0 findings** (logs/open-census-dn-s12.out;
its first run on the dry output read 24 REDECLARED, every one ConstIrr's declarations seen twice because I had passed a copy of
a file the tree already held, so the instrument fires).

## Predictions
| id | prediction |
|---|---|
| DS1 | The six generated objects are byte-equal to the dry run (measured above). |
| DS2 | **bf-963, the probe** (`attempts/DnS12Probe.lean`; ConstIrr is built on the way as an import): `saltbuild EXIT=1` with **exactly ONE error** in both orders (`:L:C: error` 1, `^error:` 0), at **line 62**, R1 `r1_free`: the kernel's decision procedure refuses a goal with free variables (the message names free variables). Everything else in the probe is green: P1–P5 (the closed core's checker, wfB, fnOk, ok2, table bound, each `decide +kernel`) and **G1 `g1_family`, the SAME statement as R1, proved by the family from P1**. 0 `sorry`. Every printed axiom set (ConstIrr's 17 lines and the probe's 5) is a subset of `[propext, Classical.choice, Quot.sound]`. |
| DS3 | **bf-964, the stage** (targets `Brownfield.S2B.EnvDn Brownfield.S2B.TransferDn`; TypedDn and StaticsDn on the way): `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`, every printed axiom set a subset of the three. |
| DS4 | The controls, inside DS2's and DS3's builds (each a `decide +kernel`, so a wrong value fails its declaration): ConstIrr `fx_check_big` TRUE, `fx_ok2_big` FALSE; TypedDn `ctlDn_untyped` false, `ctlDn_pair` false, `ctlDn_nostore` FALSE (musl stores to dest, so crc32's store-refusing checker refuses it), `ownDn_untracked` TRUE; StaticsDn `ctlDn_ok2_big` (space = 2^63) false and **`ctlDn_ok2_bigPlain` (en = 2^63) false: a PLAIN parameter's range test is the compiler's, as the family says**. |
| DS5 | Size: no "deterministic timeout" and no "maximum recursion" in bf-963 or bf-964; each module's `Built` line under 300 s (basis: the c-ares whole's TypedWj built in 10 s at 3.4× this term's size). |
| DS6 | **bf-965, the reds** (`attempts/S12DnReds.lean`), built ONLY after bf-964 reads `EXIT=0`: `saltbuild EXIT=1`, **exactly THREE errors** in both orders. Red 1 `dn_value_typed_oldD` (dest claimed to keep its old contents `gd`) errs on **line 36**, its last `exact`, a type mismatch at `hR`. Red 2 `dn_link_capswap` (base and dest swapped in eD's arguments) errs within **lines 40–43**: the normaliser leaves the two cap slots unequal ("unsolved goals"). Red 3 `fx_ok2_norange` (the fixture's range test dropped, at 2^63) errs on **line 47**: the kernel's decision reads `false`. |
| DS7 | 3 logs (bf-963, bf-964, bf-965), inside the price's S12 range 3–7. |

## What would show the design wrong
- `dnState_zero`'s `rfl` not closing (the elaborator not reducing `zeroInts` through the tuple), or `zeroInts` not compiling by
  structural recursion (then nothing reduces it): an error at TypedDn's or the probe's `dnState_zero`.
- `checkT_app_irr`'s rewrite under the checker's `match` failing in both of its alternatives: an error in ConstIrr.
- `intsInRange_dnState`'s `simp only` leaving a goal (the tuple's zeros not discharged by `inRange 0 = true`).
- A peel or a family rewrite not firing because the generated text is not the lemma's syntactic pattern ("motive" or "did not find
  instance" at a `rw`).
- `dn_inst_eq` not closing because the normaliser leaves a substitution under `dnFix` that `dnFix_subst` does not match.
- The bridge `dn_claim_x` not elaborating from DnClaim's text (an unopened DNV name, or DnClaim's `∀` not unfolding at
  application).

## Not in this stage
Stage 3 (SrcInRange over 32 blocks, the planner first), X1/X2, the witness at D4 and the walk (PRICE-MUSL-DN-X86 §3).
`dn_compile_noovf` keeps `hsrc` open, as every template Env stage does. LIMITS carried from row 846: `Triple` is fault freedom
plus partial correctness; B1 is assumed; MsgLen is a hypothesis.
