# SURVEY — STATUS-vir row 583: a machine statement-identity check for C3-type claims (design; no Lean yet)

Written 2026-12-02 by the 130th vir head on local branch `brownfield-layer`, while stage 3's build of row 585 queued. **A design, not
a prediction:** the first build of the tool gets its own pin.

## The claim type
"Theorem B's statement is generic theorem A's statement at these arguments, up to these NAMED changes." Two cases:
- **C3 (RESULTS-S2B-COMPOSE).** crc32_x86 against S3.B.compile_x86_proved. The named change: the done branch's VRel argument is
  crc32's value instead of the run's. It was read BY EYE because `#check` elides at depth (`⋯`).
- **SX3 (PREDICTIONS-STRLCPY-X86).** strlcpy_x86 against the same generic, with strlcpy's names. It will have the same blind spot.

## Two instruments considered
1. **A text diff of pretty-printed statements** (`set_option pp.deepTerms true`, `pp.proofs true`, `pp.maxSteps` raised). It is cheap,
   but fragile: notation, `⋯` limits and line breaking all move with the printer, and a diff of two statements over different
   binders reads every rename as a change.
2. **A MetaM probe (recommended).** `#stmt_id A B (args := […]) (allow := […])`:
   - Instantiate A's type at B's own binders. Introduce B's hypotheses as free variables and feed them to A's binders by an
     explicit mapping (positional, or by name where the binder names agree).
   - Reduce both conclusions with `instantiateMVars` and `headBeta` only, never `whnf`, so a definitional unfolding is not taken
     for identity.
   - Compare the two `Expr`s by a structural walk. Every disagreement is reported with its path. A disagreement is ACCEPTED only
     if it matches an entry of `allow`, written as a pair of patterns (old subterm, new subterm).
   - The check passes iff every disagreement is allowed AND every `allow` entry fired at least once. An unused allowance is a
     finding: it means the claim names a change that is not there.
   It sees no printer, and its output is a list of paths. A reader needs no trust in the printer.

## Red first (the tool is validated by its ability to fail)
- R1: a planted EXTRA change (e.g. `σ'` for `σ` in one VRel argument) must be reported as an unallowed disagreement.
- R2: an `allow` entry that matches nothing must fail the check.
- R3: B = A at A's own arguments passes with an empty `allow`, the control.

## Cost and order
- About 80–120 lines of MetaM and one file of checks; 2–4 builds.
- It comes AFTER row 585's stage 4. Then it scores SX3 and C3 by machine, and both RESULTS files get an addendum.
- It does not block stage 4. SX3 stays as pinned, read by the same means C3 was until this tool lands.
