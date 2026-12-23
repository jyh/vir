# PREDICTIONS-DN-M2-S12 — STATUS-vir row 873, stage S12: the agent-written musl fix M2 `__dn_expand`, typed lift, statics, the two-cap Env and the store-carrying Transfer from `dnM2_claim` (pinned before any build)

Written 2026-12-07 by the 234th vir head on local branch `brownfield-layer`. **Pinned BEFORE bf-1028 and bf-1029; no build ran
this head before the pin.** The objects are committed with this file. The stage is PRICE-MUSL-M2-X86's S12 (2–4 logs, an
estimate; v1.1.2's actual 3).
ASSUMED (B1, T's ONE-REGION rule) in every result below: end and src are offsets into base's region within its length.

## The generator: a re-aim of row 849's, and the two things M2's claim forces
`tools/mk_dn_m2_s12.py` was made from `tools/mk_dn_s12.py` (row 849, musl v1.1.2; RESULTS-DN-S12 7/7) by an exact TOKEN RENAME
(every generated declaration carries `M2`: `eTyDnM2`, `dnM2Fix`, `dnM2State`, `dnM2Core`, `dnM2_value_typed`, …; the external
names are M2's L2 objects `DNV.M2.FatDnM2`, `DNV.M2.e_m2`, `DNV.M2.eDnM2_eq`), then hand edits where M2 is not v1.1.2:
- **The claim.** v1.1.2's `DnClaim` is a `Triple` whose post holds `DNS.dnSpec …`, a total function. M2's spec `DNS.dnSpecM2`
  is fuel-indexed and returns an Option, so `DNV.M2.DnClaimM2H` (GreenDnM2H2, row 865) takes a fuel `n`, a result `r` and
  `DNS.dnSpecM2 (msgOf base fb en) en src space n = some r`, and is a `TripleH` (`Triple ∧ halting`, Brownfield/TripleH.lean).
  The generator reads its binders, its five hypotheses (the spec's named `hSpec`, the four others by their heads, as v1.1.2's),
  its precondition, instance and post from its text. The bridge `dnM2_claim_x` is DnClaimM2H at explicit binders, its **`.1`**,
  the partial `Triple` S1's converse consumes (the price's "`dnM2_total.1` is the partial Triple"). `dnM2_value_typed` is the
  transfer at ANY fuel; **`dnM2_value_typed_total`** is the TOTAL corollary from `DNV.M2.dnM2_total : DnTotalM2H`, at
  DnTotalM2H's own fuel `(DNS.dnBoundM2 src space)`, read from its text after DnTotalM2H is checked line by line against
  DnClaimM2H (the same binders without `n` and `r`, the same hypotheses without the spec's, the same TripleH and post lines).
- **A capture the generator now refuses.** v1.1.2's transfer proof opens with `obtain ⟨n, hI⟩ := (s1_refines …)`; with M2's fuel
  binder also named `n`, the bridge's later `n` would have been S1's step count, not the fuel `hSpec` speaks of. The proof's local
  is now `kI`, and the generator REFUSES (rc 2) any `obtain` name that a claim binder or hypothesis also names. Red backwards: the
  generator with `kI` restored to `n` (a scratch mutant beside symlinks to this tree) refused, rc 2: "the transfer proof binds
  ['n'], which the claim's binders or hypotheses also name". (Recorded by the generator's own run, not a log here.)
- **The reds.** (1) and (2) are v1.1.2's shapes. (3) is new: the link claimed to musl v1.1.2's term (`DNJ.e_v2`, rewritten by its
  own `DNV.eDn_eq`, which M2's import chain GreenDnM2H → GreenDn1H → GreenDnJH4 → GreenDnJ4 already holds) in place of M2's,
  so the link is shown to name M2's program, not merely a well-formed one. v1.1.2's third red (ConstIrr's fixture) and its probe
  are not regenerated: the family's red-first ran at bf-963 and ConstIrr is unchanged.

Everything else is row 849's design, unchanged: `eTyDnM2 en src space` is T's entry (splice_entry.py's text over
TL_dn_expand_m2_mcvj.lean) with its `ofInt` letOp annotated and the app into the dispatcher replaced by
`.app dnM2Fix (dnM2State en src)`; `dnM2Core := .app dnM2Fix (dnM2State 0 0)` is the closed twin whose facts the KERNEL decides;
`space` comes off by LowerRetype's peel and the plain `en`, `src` by ConstIrr's family; links by the normaliser and erasure; the Env
is EnvCv's `envRel_cap2` (Γ₀ = [CAP_dest, CAP_base], read from the CAP-VAR header). The generator's printout is
logs/mk-dn-m2-s12.out.

## The objects (generated; no hand-written Lean)
`Brownfield/S2B/TypedDnM2.lean` (125 lines), `StaticsDnM2.lean` (91), `EnvDnM2.lean` (32), `TransferDnM2.lean` (100),
`attempts/S12DnM2Reds.lean` (54).
**Measured before the pin:** a dry run into a scratch directory and the run in this tree are byte-equal (`cmp` 0 for the five
generated files and for the printout). tools/open_census.py over the five tree files: **0 findings** (logs/open-census-dn-m2-s12.out;
import closures of 165–174 indexed files each). Its control: v1.1.2's TypedDn.lean passed as a `--dry` copy reads 24 REDECLARED,
rc 1, so the instrument fires.

## Predictions
| id | prediction |
|---|---|
| DM1 | The five generated objects are byte-equal to the dry run (measured above). |
| DM2 | **bf-1028, the stage** (`PRIO=P1 ./logged-build.sh bf-1028 Brownfield.S2B.EnvDnM2 Brownfield.S2B.TransferDnM2`; TypedDnM2 and StaticsDnM2 on the way): `saltbuild EXIT=0`, 0 errors in both orders (`:L:C: error` 0, `^error:` 0), 0 `sorry`. 28 `#print axioms` lines in the four modules (TypedDnM2 11, StaticsDnM2 10, EnvDnM2 1, TransferDnM2 6), every set a subset of `[propext, Classical.choice, Quot.sound]`; `dnM2_value_typed_total`'s set equals `dnM2_value_typed`'s. |
| DM3 | The controls, inside DM2's build (each a `decide +kernel`, so a wrong value fails its declaration and DM2's EXIT): TypedDnM2 `ctlDnM2_untyped` false, `ctlDnM2_pair` false, **`ctlDnM2_nostore` FALSE** (M2 stores to dest, so crc32's store-refusing checker refuses it), `ownDnM2_untracked` TRUE; StaticsDnM2 `ctlDnM2_ok2_big` (space = 2^63) false and `ctlDnM2_ok2_bigPlain` (en = 2^63) false. |
| DM4 | The Transfer: `dnM2_claim_x` elaborates as DnClaimM2H's `.1` with no unfolding written (TripleH unfolds under the projection), and `dnM2_value_typed_total` closes by the one `obtain` from `dnM2_total` and the any-fuel theorem at `(DNS.dnBoundM2 src space)`. Both inside DM2's EXIT=0. |
| DM5 | Size: no "deterministic timeout" and no "maximum recursion" in bf-1028; each of the four modules' `Built` line under 300 s (basis: v1.1.2's four built in 1.6–3.7 s, RESULTS-DN-S12 DS5; M2's term is smaller, PRICE-MUSL-M2-X86). |
| DM6 | **bf-1029, the reds** (`PRIO=P1 ./logged-build.sh bf-1029 attempts/S12DnM2Reds.lean`), built ONLY after bf-1028 reads `EXIT=0`: `saltbuild EXIT=1`, **exactly THREE errors** in both orders (`:L:C: error` 3, `^error:` 0). Red 1 `dnM2_value_typed_oldD` (dest claimed to keep its old contents `gd`) errs on **line 38**, its last `exact`, a type mismatch at `hR`. Red 2 `dnM2_link_capswap` errs on **line 43** (its statement line, at the `by`), "unsolved goals", the two cap slots unequal. Red 3 `dnM2_link_v112` errs on **line 50** (its statement line, at the `by`), "unsolved goals", the goal holding `FatDnM2` on one side and `FatDn` on the other. 0 `sorry`. |
| DM7 | 2 logs (bf-1028, bf-1029), inside the price's S12 range 2–4. |

## What would show the design wrong
- `.1` not elaborating on DnClaimM2H's application (TripleH not unfolded under projection notation): an error at TransferDnM2's
  `dnM2_claim_x`; then the bridge needs `(… ).1` through `TripleH`'s definition, written.
- The total corollary not closing: the ∃ statement's ∀ order not the any-fuel theorem's argument order, or `dnM2_total`'s
  ∃ not destructuring as `⟨r, hSpec, -⟩`.
- `dnM2State_zero`'s `rfl`, `dnM2Arg`'s `match` through `DNV.M2.e_m2`'s `raiseT`, `intsInRange_dnM2State`'s `simp only`, or
  `dnM2_inst_eq`'s normaliser not closing on M2's tuple (v1.1.1's layout, `sDn1` at GreenDn1H.lean:39: no `s_i`, `s_dend` or `s_cond`, which v1.1.2's `sDn` holds).
- Red 3 erring somewhere else than its statement line (e.g. `rw [DNV.eDn_eq]` not finding its instance): then it is not a red of
  the claim it states, and it is re-pinned, not counted.

## Not in this stage
Stage 3 (SrcInRange over M2's 28 blocks; RE-PRICE there), X1/X2, the witness (D4 re-read against `dnBoundM2` first) and the walk
(PRICE-MUSL-M2-X86, rows 874–877). `dnM2_compile_noovf` keeps `hsrc` open, as every template Env stage does. LIMITS carried from
row 865: `Triple` is fault freedom plus partial correctness (the TYPED instance's halting is not carried; DnTotalM2H's halting half
is about the L2 term); B1 is assumed; MsgLen is a hypothesis.
