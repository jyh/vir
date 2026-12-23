# PREDICTIONS-UNESC-W-S12 — STATUS-vir row 825, stage S12: sudo set_cmnd's FIXED W twin, typed lift, statics, a four-cap Env and the store-carrying Transfer (pinned before the builds)

Written 2026-12-06 by the 198th vir head on local branch `brownfield-layer`. **Pinned BEFORE bf-904 and bf-905; no probe
build.** The objects are committed with this file. The stage is PRICE-UNESC-W-X86 §3's S12 (estimate 4–10 logs). **Every result
names the helm's condition (@130,049,419): under `--in-tag` the caller's pointer array holds TAGS (0 NULL, j the caller's string
s_j), not addresses, at x86 too, so the program is not byte-for-byte sudo's caller.**

## 1. The template's READ list against W's term (each asserted count, read before the pin)
`tools/mk_unesc_w_s12.py` is `tools/mk_cares_whole_s12.py` (row 801, RESULTS-CARES-WHOLE-X86-S12 6/6) re-aimed. Each shape the
template asserts was read against W's objects; four differ, and each difference is an assertion in the new generator:

| template asserts (c-ares whole) | W reads | where read |
|---|---|---|
| Γ₀ from the CAP-VAR header, four caps | four: `[s2, s1, call, NewArgv]` (index 0 first) | TL_unesc_w_fixed_mcvj.lean:7 |
| five `(ARG_x : Int)` parameters, five `ofInt` letOps in order | **NONE**: `def unesc_w_fixed_mcvj  : Code :=`, the entry IS `(.app (.code true …_body) STATE)`; 0 `ARG_`, 0 `.ofInt` after the entry's def | TL:17 |
| the app into the dispatcher found once inside the letOps | splice_entry.py's output is exactly `.app FatWv (STATE)`; splice_entry_cv.py's is exactly `.app FatWv (STATE_c)` and **byte-equal to eWv'_eq's right-hand side** (GreenUnescWJV3:31, before ` := rfl`) | both splice tools |
| result `bits wN` from the first post value and sW's `s_retval : BitVec N` | **a POINTER pair** `(.pair (.const (.bool true)) (.const (.int 0)))` ⇒ `prod tbool tint`; sWv's `(s_retval : Int)` and `(s_retval_nul : Bool)`; dRetWv's two `ret`s of a `(bool, ·)` pair | GreenUnescWJV3:97, GreenUnescWJ:29,36 |
| query_wj: precondition line, instance line `(eWj' A)`, PostW line, 4 post values; 8 single-name hypotheses | unesc_w_cvj_value: precondition AND instance on ONE `Triple` line; **21 binder groups, 31 names** (several multi-name: `(z1 z2 : Int)`), passed in order; PostWv's 13 arguments, the first 11 its own parameter names | GreenUnescWJV3:87–98 |
| PostW's regions with three contents filled (hC hB hL) | PostWv's regions with ONE filled (hC := `put call ((joinW s1 s2 f1 f2 z1 z2 ts).dropLast ++ [0]) fu`); NewArgv, s1, s2 unchanged | GreenUnescWJ:40–42 |
| five peels per fact (`rw [checkT_ofInt, …]`) | **0 peels**: `eTyUw := uwCore`, each fact `unfold eTyUw; exact uwCore_…` | (follows from row 2) |
| Transfer's fix at `wfB 5` (under five binds) | the fix at `wfB 0`, which Statics already declares (`uwFix_wfB0`); the Transfer declares only `uwFix_fnOk`, `FatWv_wfB0`, `FatWv_fnOk` | (follows) |
| control (b) refuses `prod tbool tint` (D6's type) | the pair IS W's type, so control (b) refuses `bits w64` (TypedUj's `ctlUj_bits` form) | TypedUj.lean:46 |
| `ctlWj_ok2_big`: a parameter out of range fails ok2 | **NO ANALOGUE** (no parameter, so no range premise to fail); DECLARED, not replaced | |

## 2. Measured before the pin (no Lean)
- **Generation:** `python3 -I tools/mk_unesc_w_s12.py` (printout logs/mk-unesc-w-s12.out) rc 0; the five objects and the printout
  byte-equal (`cmp` 0) to a dry run into scratch.
- **Opened-name census** (tools/open_census.py on the dry outputs): the FIRST dry run read **14 REDECLARED** findings, the `wv`
  prefix being TypedEv's (`wvTa`, `wv_typedB`, `wv_link`, `wv_value_typed`, …); renamed to `uw` (git grep: no `uw_`, `Γuw`,
  `eTyUw`, `uwFix`, `uwCore`, `uwState` anywhere before), the census reads **0 findings over 5 files**. The rename first missed
  the qualified `#print axioms Brownfield.S2BS.wv_…` lines (14; the boundary excluded `.`); the generator now REFUSES a
  `#print axioms` naming a declaration not in its own file, red first: a mutant printing `wv_lowerT_link` refused rc 2.
- **Import union** (a scratch script over open_census's index): EnvUw imports the c-ares whole's `EnvWj` (for `envRel_cap4`)
  beside W's chain, which no module did before. The union's 166 indexed files carry 37 same-name pairs, and **every one sits
  inside a single import's own closure** (each already built), **0 between a file reachable only through EnvWj and one only
  through W's side**; a planted `Brownfield.S2BS.wv_typedB` beside TypedEv is found (control). LIMIT: the index's namespace
  tracking is lossy for some files (it prints `CodeRel`, `checkT_sound` unqualified), which over-reports, not under-reports.

## 3. The objects
`Brownfield/S2B/TypedUw.lean` (105 lines), `StaticsUw.lean` (71), `EnvUw.lean` (33: `uw_compile_noovf`, EnvWj's `envRel_cap4`
imported), `TransferUw.lean` (92: `uw_lowerT_link`, both fragment facts, `uw_value_typed`). `uw_value_typed`'s binders are
unesc_w_cvj_value's verbatim (31 names in order); its post is PostWv's region conjunction with the call contents filled, VALUE
`(true, 0)` AND STORE. The reds, `attempts/S12UwReds.lean` (66 lines), each a green theorem's text whole with ONE edit:
1. `uw_value_typed_oldC`: call's region claimed to hold its OLD contents `fu`, where the program writes the joined arguments.
2. `uw_link_swap12`: the link to `WV.eWv'` with s1 and s2 swapped in its arguments.

## 4. Predictions
| id | prediction |
|---|---|
| US12-1 | The five committed objects and the printout are byte-equal to a fresh regeneration into scratch (`cmp` 0 each). |
| US12-2 | bf-904, targets `Brownfield.S2B.EnvUw Brownfield.S2B.TransferUw` (TypedUw and StaticsUw built on the way): `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`; 20 `#print axioms` lines, each a subset of `[propext, Classical.choice, Quot.sound]`. |
| US12-3 | The controls, inside US12-2's EXIT=0 (a wrong value fails its `decide`): `ctlUw_untyped` false; `ctlUw_bits` false; `ctlUw_nostore` FALSE (W stores through `to` into call, so crc32's store-refusing checker refuses it); `ownUw_untracked` TRUE. |
| US12-4 | Size: no "deterministic timeout" and no "maximum recursion" in bf-904; each of the four modules' `Built` line reads under 300 s. Basis: the c-ares whole's four modules built in ≤ 10 s each at 4.7× W's size (RESULTS-CARES-WHOLE-X86-S12 SB4). |
| US12-5 | The reds are built ONLY after bf-904 reads `EXIT=0`. bf-905 `attempts/S12UwReds.lean`: `saltbuild EXIT=1`, exactly TWO errors in both orders. Red 1 errs on **line 58** (its last `exact`, `hR` against `fu`). Red 2 errs within **lines 61–65**, I expect line 62 (the statement's `by`: the normaliser leaves the s1/s2 cap slots unequal). |
| US12-6 | 2 logs (bf-904, bf-905). |
| US12-7 | No existing file is edited by the stage: `git diff --name-only --diff-filter=MDR <this pin>^..HEAD` lists 0 files at the score. |

## What would show the design wrong
- `uw_inst_eq` not closing: the normaliser leaves a substitution under `uwFix` that `uwFix_subst` does not match.
- `lift_tyUw`'s `simp only` not closing because `lowerA` of the spliced state is not syntactically T's state.
- `uw_value_typed`'s `obtain` patterns not matching PostWv (its `v = v0 ∧ regions` shape is PostW's; read, not built).
- A `decide +kernel` the kernel cannot finish (US12-4).

## Not in this stage
Stage 3 (SrcInRange over 29 blocks; S3a's generic let-of-ite rule first), the stage-3 transfer to the typed instance, and x86
by G_mem with the read-back. `uw_compile_noovf` keeps `hsrc` open, exactly as the template's Env stages do. Row 823's limits
ride with every result: two strings, the trusted allocator, ts = [] outside the claim.
