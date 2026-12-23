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

## Addendum 1 (2026-12-02, the 131st vir head, before any pin): the design cannot score C3/SX3/UX3 as written
- **The finding.** C3's claim (RESULTS-S2B-COMPOSE) names THREE changes against compile_x86_proved's FIRST CONJUNCT:
  - (a) `∃ W', R3 … W' …` becomes `∃ ws m', R3 … (.done ws, m') …`;
  - (b) `∨ W'.1 = .ovf` is absent;
  - (c) `valOf w` becomes the program's value.
  Only (c) is a leaf substitution. (a) eliminates a binder and an equation, and (b) deletes a disjunct. The design above accepts
  only (old subterm, new subterm) allowances, so a walk of crc32_x86 / strlcpy_x86 / unesc_x86 against compile_x86_proved reports
  (a) and (b) as unallowed disagreements, and no allowance can name them. The generic is also a CONJUNCTION (a return part and an
  SrcN part); the specifics state only the first conjunct.
- **Read from:** Brownfield/S3T/Proved.lean:49 (the statement) against X86Cv.lean:40, X86Sv.lean and X86Uv.lean (row 586).
- **Remedy (recommended): make (a) and (b) a THEOREM, and leave the tool leaf-only.**
  - State once, generically, the no-ovf form G: given compile_refines_noovf's conclusion (every returning ⟶₂ run is matched by a
    word run ending `.done ws` with `VRel … (valOf w) ws`), the x86 run is R3-related to `(.done ws, m')`, or takes the resource
    exit. That is exactly the composition crc32_x86, strlcpy_x86 and unesc_x86 each re-prove (s2_init, S3.B.lift3u,
    S3.B.word_no_fault), so (a) and (b) become a proved generic statement and stop being a claim about text.
  - Each program's x86 theorem is then G's instance with ONE named change, (c). The tool, as designed, scores that change by
    machine: its allowance is (the local `w`, the program's value head).
  - As a side effect, a fourth program's x86 file shrinks to one application of G.
- **The rival:** a tool with structural allowances (binder elimination, disjunct deletion). It is more MetaM, and the allowances
  then describe proof-relevant shape changes as text again.
- **Order:** G first (a generic theorem, pinned, about 60 lines, 1–2 builds), then the tool against G (R1–R3 unchanged), then C3,
  SX3 and UX3 scored by machine. This addendum supersedes "It comes AFTER row 585's stage 4. Then it scores SX3 and C3 by
  machine" above: the tool scores them only against G.
