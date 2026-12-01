# PREDICTIONS amendment 29 — the fixed-width modular layer, Lean arm (OBJECT-MODINT; ruled at the 11-30 sitting, ASK 6)

Written 2026-11-30 by the 106th vir head, **with OBJECT-MODINT and BEFORE any layer file or layer build**. The writer is also the
builder, so every row is a COUNT read from build logs and git, never a judgment. Each row says whether it was written blind or
INFORMED.

**What was known when this was written.**
- vir's price of 11-29 (seat record): the layer 20–50 builds; S2 15–40; S3 60–150; **95–240 builds in all, 3–6 vir heads**. The
  widest bar is S3. The estimate is by analogy with the Lean compiler's own record: S1 9 builds, S2 41, S3 137.
- The 11-29 spike (local branch `modint-spike`, Lean core and S3's environment, nothing scored imported): 19 representation lemmas
  in 2 green builds of 5; `norm_add32_run` in 1 build; `norm_sext32_run` in 10, where the bit-vector fact took builds 5–10 once
  `bv_decide` was excluded; `idiv_guard` in 2. **The spike's builds are not counted below.** They are reported beside, and a spike
  lemma reused in the layer counts at its first layer build.
- The ruling: no `bv_decide`; signed overflow a FAULT at the operation; K-M2 one theorem.

**How builds are counted (the instrument, fixed here).**
- Every layer build runs through `../saltbuild.sh` and writes its log as `<project>/logs/ml-NNN.log` (layer) or `ml-mut-NNN.log` (a
  mutant), in the lake project it builds: `l2/`, `compiler/` or `s3/`.
- A BUILD is one log carrying a `saltbuild EXIT=N` line, whatever N is. Audit runs (`ml-audit-NNN`) and mutant runs are counted
  beside, never in the total.
- A part's builds are the logs in its project. A log in a project the part does not own is attributed by the file its commit
  touches. The layer is `l2/`; S1 and S2 are `compiler/`; S3 is `s3/`.
- A HEAD is a vir head that commits at least one layer build log. Every layer commit's subject ends with `[h<N>]`, the head that
  made it, so the count is read from git alone.

| id | prediction | measured by | falsified if | written |
|---|---|---|---|---|
| MI1 | **Total:** M1–M3 and K-M1–K-M2 close in **95–240** layer builds. | the `ml-NNN` logs on the layer branch, counted | > 240, or < 95 | INFORMED (the price) |
| MI2 | **Heads:** **3–6** vir heads. | the distinct `[h<N>]` tags on commits that add an `ml-` log | > 6 | INFORMED |
| MI3 | **Where it pays:** S3 takes the most builds of the four parts (layer · S1 · S2 · S3). | MI1's counts by part | any other part ≥ S3 | INFORMED |
| MI4 | **Statements kept:** no scored root theorem of l2/, compiler/ or s3/ has its statement TEXT edited. The extension only adds constructors, cases and new theorems. | the root theorems' statement text, diffed between the pre-layer sha and the close | any root's statement text is edited | blind |
| MI5 | **K-M2 is small:** "no `int` arithmetic ⇒ no OVERFLOW check" closes in **≤ 20** builds, after the layer is in S3. | the builds of the commit range that adds K-M2 | > 20 | INFORMED (the price's "≤ 1 head") |
| MI6 | **Normalised:** S3 emits **no** 8-, 16- or 32-bit x86 form for the layer's operators. Every narrow value is re-normalised in a 64-bit register. | a census of S3's emitter (every sized form it can emit) | any narrow form is emitted | INFORMED (the spike) |
| MI7 | **The hand-proof cost:** at least one bit-vector fact that the layer needs closes by `bv_decide` only through its SAT path, and so it is proved by hand. | the layer's own `bv_decide` control (an audit file run outside the scored tree, its `#print axioms` read) | no layer fact needs the SAT path | INFORMED (the spike's `sext_by_shifts`) |

**Scoring:** at the layer's close (K-M1 and K-M2 green, with the axiom receipt), or at its checkpoint, whichever comes first. The
checkpoint is 240 builds, or the end of the 6th head with a layer log. **RESULTS-18.** A row whose part is not reached is
UNREACHED, never FALSIFIED.
**What would show this file wrong:** a row edited after the first layer build. A count that the logs and git cannot reproduce. A
layer build log that is missing from the count.
