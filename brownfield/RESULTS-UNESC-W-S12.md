# RESULTS-UNESC-W-S12 — STATUS-vir row 825, stage S12: sudo set_cmnd's FIXED W twin, typed lift, statics, a four-cap Env and the store-carrying Transfer

Scored 2026-12-06 by the 198th vir head against PREDICTIONS-UNESC-W-S12 (pin 7a4865eb). Two logs: bf-904 and bf-905; no probe.
**7 of 7 HOLD.** **Every result names the helm's condition (@130,049,419): under `--in-tag` the caller's pointer array holds TAGS
(0 NULL, j the caller's string s_j), not addresses, at x86 too, so the program is not byte-for-byte sudo's caller.**

## Scores
| id | verdict | the reading |
|---|---|---|
| US12-1 | **HOLDS** | A fresh regeneration by tools/mk_unesc_w_s12.py into scratch after both builds: `cmp` 0 for the five objects and the printout. |
| US12-2 | **HOLDS** | bf-904 (`Brownfield.S2B.EnvUw Brownfield.S2B.TransferUw`): `saltbuild EXIT=0`, errors 0 in both orders (`:L:C: error` 0, `^error:` 0), 0 `sorry`. 20 axiom lines from the four modules, 0 outside the three (`sort | uniq -c` over the log's lines): 14 on [propext], 4 on [propext, Quot.sound], 2 on all three; per declaration below. |
| US12-3 | **HOLDS** | Inside US12-2's EXIT=0: `ctlUw_untyped` false, `ctlUw_bits` false, `ctlUw_nostore` FALSE (the store clause is load-bearing), `ownUw_untracked` true. Each value is `decide +kernel`'s, so a wrong one would have failed its declaration. |
| US12-4 | **HOLDS** | 0 "deterministic timeout" and 0 "maximum recursion" in bf-904. `Built` lines: TypedUw 5.8 s, StaticsUw 2.2 s, EnvUw 1.1 s, TransferUw 1.6 s, each under the 300 s band by 50× or more. The c-ares whole's StaticsWj and EnvWj were REPLAYED, not rebuilt (EnvUw's import of `envRel_cap4`). |
| US12-5 | **HOLDS** | Built after bf-904 read `EXIT=0`. bf-905 `attempts/S12UwReds.lean`: `saltbuild EXIT=1`, TWO errors (`:L:C: error` 2, `^error:` 0). **58:30**, red 1's `exact`: "Application type mismatch" at `hR`, the program's call region `put call ((joinW …).dropLast ++ [0]) fu` against `fu`. **62:148**, red 2: "unsolved goals" at the statement's `by`; the goal shows the state's cap slots NewArgv, call, s1, s2 on the left against NewArgv, call, s2, s1 on the right, exactly the swap. |
| US12-6 | **HOLDS** | 2 logs, bf-904 and bf-905. |
| US12-7 | **HOLDS** | `git diff --name-only --diff-filter=MDR 7a4865eb^..HEAD` lists 0 files (measured before this file's commit and again after it). |

Axiom lines, per declaration (bf-904): [propext] `lift_tyUw`, `uwCore_check`, `uw_typedB`, `ctlUw_untyped`, `ctlUw_bits`,
`ctlUw_nostore`, `ownUw_untracked`, `uw_wfB`, `uw_fnOk`, `uw_ok2`, `uw_hT`, `uw_good`, `uw_hlen`, `uw_frag_eWv'`; [propext,
Quot.sound] `uw_inst_eq`, `uw_link`, `uw_lowerT_link`, `uw_frag_typed`; [propext, Classical.choice, Quot.sound]
`uw_compile_noovf`, `uw_value_typed`.

## What is now proved (Lean, over T's unmodified hardened W term)
Stages 1 and 2 of the S2B chain for sudo 1.9.5p2's set_cmnd W twin, each green at the first build:
- **the typed lift** `eTyUw` (T's dispatcher re-annotated by `retypeA`, applied to T's initial tuple), a TypingB derivation at
  the POINTER result `prod tbool tint` (`uw_typedB`), whose erasure is T's term (`lift_tyUw`);
- C2's statics and the table bound (`uw_wfB`, `uw_fnOk`, `uw_ok2`, `uw_hT`), each the kernel's fact about the closed core;
- the closed instance's link to the L2 term `WV.eWv'` (`uw_link`, `uw_lowerT_link`), by the normaliser and erasure;
- **`uw_compile_noovf`**: every returning ⟶₂ run of the typed instance is matched by a word run of S1∘S2's compiled code that
  ends `done` with a `VRel`-related result, against the scaled loader's layout and memory, with EnvWj's four-cap `envRel_cap4`
  in Γ₀'s order (`[s2, s1, call, NewArgv]`); `SrcInRange` (`hsrc`) open;
- **`uw_value_typed`**: row 823's value (`unesc_w_cvj_value`) on the instance S2B compiles, VALUE AND STORE: a returning run
  returns `(true, 0)` (user_args, not NULL) and leaves call holding `(joinW …).dropLast ++ [0]` (each argument unescaped, joined
  by single spaces, NUL-ended), NewArgv, s1 and s2 unchanged. unesc_w_cvj_value's 31 binders verbatim.

## The method (what the re-aim measured)
- **The split design at zero parameters is the core alone.** W's entry IS the app into the dispatcher, so there is no letOp
  layer and no peel; each fact is `unfold eTyUw; exact uwCore_…`, the core decided by the kernel. The generator asserts the
  absence (0 `ARG_`, 0 `.ofInt` after the entry's def) rather than running the template's peels on an empty list.
- **A splice cross-checked against an existing proof:** the closed splice is asserted byte-equal to eWv'_eq's right-hand side,
  which row 823 proved by `rfl`; so `uw_inst_eq` and `eWv'_eq` normalise to one text.
- **The open census pays before the pin:** the template's `wv`-style prefix collided with TypedEv's 14 names in the import
  closure; renamed to `uw` before any build. The generator now refuses a `#print axioms` that names a declaration not in its
  own file (the rename's miss, caught at the dry read; red first on a mutant).
- **An import of another chain's module is censused as a union:** 0 same-name pairs outside one built import's closure.

## Limits
- `uw_compile_noovf` keeps `hsrc` (SrcInRange) open, as every template Env stage does. Stage 3 discharges it, after S3a's
  generic let-of-ite rule (PRICE-UNESC-W-X86 §2).
- Nothing here is at x86 (X1/X2 follow stage 3).
- Row 823's limits ride with it: two strings (T's `--in-tag 2`), the trusted allocator (call's length IS sizeW), ts = [] outside
  the claim, partial correctness only.
- The whole's `ctlWj_ok2_big` has no analogue: W has no parameter, so S2's range test has no premise to fail. Its
  non-vacuity is the c-ares whole's control, not re-measured here.

## Cost
2 logs (bf-904, bf-905), below PRICE-UNESC-W-X86 §3's S12 estimate of 4–10. No probe: the c-ares whole's two probes (bf-790,
bf-791) had already measured the design and built LowerRetype's generic lemmas.
