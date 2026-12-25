# PREDICTIONS — STATUS-vir row 705, stage 2: p1's statics, env and value transfer (S2B's compile_refines_noovf, all but SrcInRange)

Pinned 2026-12-04 by the 168th vir head on local branch `brownfield-layer`, BEFORE any of the three files below exists. It is
**CONDITIONAL on stages 0b (PREDICTIONS-SUDO-P1-CV) and 1 (PREDICTIONS-SUDO-P1-TYPED) going green**: both are queued unbuilt
(bf-401, bf-404) at this pin. If either is red, this file's premises are re-read before any stage 2 build, and the re-read is
recorded here as a dated addendum, never as an edit. Row 586 stage 2 (PREDICTIONS-SUDO-D6-STATICS, RESULTS-SUDO-D6-STATICS) is the
template: D6's three files, green at their first build (bf-276), with one pinned red (bf-277).

## The object (three files and one red, written by tools/mk_unesc_p1_s2.py; namespaces as D6's)
The tool takes D6's files under COUNTED replacements. Each count was derived by script over the sources (25 names, among them
UV.eUv'→UP.eUp', Γu→Γp, uvTr→upTr, eTyU→eTyUp and every `uv_`/`ctlU_` lemma name to `up_`/`ctlUp_`, plus the pin ids US→PS).
The tool refuses on any other count and on an old name or phrase (D6 as a word, vOfP, hOfP, `UV.`) left below the header. Each
header comment is replaced whole.
- **`Brownfield/S2B/StaticsUp.lean`** (`Brownfield.S2BS`, 63 lines): StaticsUv after names, over stage 1's `eTyUp`: `upBody`
  under the two binds, `up_ok2` and the control `ctlUp_ok2_big` (size = 2^63), `up_hT_len`, `up_hT`, `up_good`, `up_hlen`, and
  `up_link : raiseT (lowerT (instL 0 [cap fr, cap ua] (eTyUp size k))) = UP.eUp' ua size fr k` by `rfl`.
- **`Brownfield/S2B/EnvUp.lean`** (`Brownfield.S2BE`, 32 lines): `up_compile_noovf`, EnvUv's `uv_compile_noovf` after names:
  `envRel_cap2 hf hu` (from's cap first), `loader_ok`, `hsrc` open; the compiled run starts from `[scaleLay fr, Lf, scaleLay ua,
  Lu]` and its result is VRel-related at `upTr = prod tbool tint`.
- **`Brownfield/S2B/TransferUp.lean`** (`Brownfield.S2BS`, 61 lines): `up_lowerT_link`, `up_frag_typed`, `up_frag_eUp'` and
  `up_value_typed`. **The proof text is TransferUv's, after names. The statement is p1's**, by four literal blocks:
  - row 704's hypotheses: TransferUv's (hsz, hk, hne, hseg) plus `hnb : NoBug fr ff 0 zs` and
    `hSD : (joinS fr ff 0 zs).length ≤ (BitVec.ofInt 64 size).toNat`;
  - p1's fixed post: `valOf w = valOf vT`, and user_args holding `put ua ((joinS fr ff 0 zs).dropLast ++ [0]) fu`. This is m2's
    TransferMvV shape (`vT`, `put`), whose proof text is D6's too;
  - the call `UP.unesc_packed_p1_cv_value … hseg hnb hSD σ σf hP hd hwf`, and the opens `SD (Seg joinS)`, `SU (put vT)`,
    `SP1 (NoBug)`.
- **`attempts/StaticsUpMutL.lean`** (PS5, one line): StaticsUp with up_link's cap list swapped to `[cap ua, cap fr]`.

## Measured before this pin (no Lean)
- The tool's dry run: every count as derived; StaticsUp 63 lines (2,687 B), EnvUp 32 (2,174 B), TransferUp 61 (3,214 B). It
  refused twice on its own survival needle first, and both were needle defects of mine, fixed in the tool: the needle `D6` matched
  the new headers, which name D6's files as the template on purpose (now read below the header only), and it matched p1's own
  module name GreenUnescD6P1CvV (now a word match).
- Sites in StaticsUp and the red: `set_option maxRecDepth 200000 in` at :51, up_link's docstring at :52, the changed line :54,
  its `rfl` at :54:108. By the rule bf-273, bf-277 and bf-287 measured (PREDICTIONS-SUDO-P1-CV Addendum 1), the declaration-level
  error sits on the docstring's line, :52.

## Predictions
| id | prediction |
|---|---|
| PS1 | `up_ok2` is green by the two-bind `show ((inRange size && true) && ((inRange k && true) && Tm.ok2 upBody)) = true`. `ctlUp_ok2_big` is `false` by `rfl`. |
| PS2 | `up_hT`, `up_good`, `up_hlen` and `up_link` are green. **`up_link` holds by `rfl` with Γ₀'s order [cap fr, cap ua]**, the order of `eUp'`'s substitution (stage 0b). |
| PS3 | `up_value_typed` is green on the three axioms, from `UP.unesc_packed_p1_cv_value`, with NO new ⟶₂ lemma and TransferUv's proof text after names. |
| PS4 | **EnvUp:** `up_compile_noovf` is green on the three axioms, with `envRel_cap2` UNCHANGED, `loader_ok`, `hsrc` open. No premise specific to p1 appears. |
| PS5 | **The pinned red** (attempts/StaticsUpMutL.lean, audit mode): **TWO errors, both on `up_link`**: "Not a definitional equality" at :52:0 and the `rfl` term's mismatch at :54:108. 0 errors elsewhere. |
| PS6 | **Budget:** ≤ 3 builds at P2 on committed sources (one green build of target `Brownfield.S2B.EnvUp` and `Brownfield.S2B.TransferUp` together, one red). `maxRecDepth 200000` is carried on each `rfl` over the term. 0 edits to any existing file. **0 hand edits** to a generated file. |

Builds: `PRIO=P2 ./logged-build.sh bf-405 Brownfield.S2B.EnvUp Brownfield.S2B.TransferUp`, then
`PRIO=P2 ./logged-build.sh bf-406 attempts/StaticsUpMutL.lean`, each on committed sources, after bf-401 and bf-404 read green.

## What would show this file wrong
- a static premise that fails for p1 and held for D6;
- a new ⟶₂ lemma, or a proof step in TransferUp that is not TransferUv's;
- any axiom beyond the three;
- `up_link` needing Γ₀'s order other than [cap fr, cap ua];
- a red whose site is not the one pinned;
- this file edited after StaticsUp exists (an addendum for a red at stage 0b or 1 is allowed, and is dated).
