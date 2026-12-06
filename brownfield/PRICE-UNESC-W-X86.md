# PRICE-UNESC-W-X86 — the x86 chain of sudo set_cmnd's FIXED W twin, priced before any Lean (STATUS-vir row 824)

Written 2026-12-06 by the 197th vir head on local branch `brownfield-layer`, after row 823 (RESULTS-UNESC-W-S4: the value at L2
from the closed program). **No Lean was run.** §1 is measured by a committed tool; §2 is READ (named lines, not built); every
figure in §3 is an ESTIMATE. **Every result this prices names the helm's condition (@130,049,419): under `--in-tag` the caller's
pointer array holds TAGS (0 NULL, j the caller's string s_j), not addresses, at x86 too, so the program is not byte-for-byte
sudo's caller.**

## 1. Measured: what W's term carries that no x86-chained term does
`python3 -I tools/unesc_w_x86_census.py` (logs/unesc-w-x86-census.out) is tools/cares_whole_x86_census.py's `report` with the
SUBJECT W's fixed twin under W0A's flags (the term every row-823 Lean file reads) and the population that tool's 13 terms PLUS
`cares_whole_j` (through x86 since rows 799–811): 14 terms, each regenerating its TL file byte for byte (CP1), the subject too.
Its `--selftest` (logs/unesc-w-x86-census-selftest.out) is 3 of 3: W1 a planted prim reads NEW; W2 the subject against a
population that contains it reads 0 NEW; W3 the subject without `movechk` is refused by CP1. **One miss, disclosed:** W3's first
form dropped `intag`, which T itself refuses (`ptr slot from holds 16`) before CP1 is reached, so the arm could not reach its
axis; it now drops `movechk`, which T accepts.
- **SIZE:** W's TL is 68,757 B, 0.21× the c-ares whole's (323,692 B), 29 blocks, Γ₀ of FOUR caps (the whole has four too: not
  new).
- **2 NEW features:** `info:intag` (the flag) and **`letE<-ite:letE/ite`, 11 sites: the tag DISPATCH** (`let y = if t = 1 then
  (let q = cap s1 in load q o) else (if t = 2 then … else load at −1)`), at every read through from and the sizing loop's read.
- **1 MORE:** `opd:bool`, 11 against a population maximum of 8 (the dispatch's tests and flags).
- LIMITS (the tool's, printed with it): syntax only; typing, statics and stage-3 verdicts are Lean's.

## 2. Read against the Lean, construct by construct (READ, not built)
- **Typing (S12).** `checkT` has an `.ite` clause checking both arms at the annotation (S2B/TypedS.lean:62), and the `letE`
  clause checks the bound code at `retypeT`'s annotation, `inferT`, with `inferT (.ite _ e₁ _) = inferT e₁`
  (compiler/VIRC/Infer.lean:38): the then-arm's type, an int load. Every arm of the dispatch ends in an int load, so the
  dispatch types under the existing checker. Row 819 (W0A) measured `wfB`, `fnOk`, `ok2` on this term; `⊢₂` is unmeasured.
- **Four caps.** The c-ares whole's four-cap `EnvRel` twin and 8-word `DriverCall` exist (rows 799–811); W's caps are the same
  count.
- **Stage 3 (SrcInRange: every reachable head in range).** Its select rule `srcR_sel` (S2B/SrcSel.lean:34) takes a let-bound
  `ite` of two `ret`s only. W's dispatch binds an `ite` whose arms are `letE`s and an `ite`, so it needs ONE new generic rule
  (a let-bound `ite` whose every arm reaches the same `rest`, each arm's load giving an in-range cell): the L2 twin of row 823's
  StepW4 (102 lines). A faulting arm (the load at −1) does not step, so SrcInRange holds there vacuously; no tag fact is needed
  at stage 3 (READ: SrcInRange quantifies over reachable configurations, NoOvfSrcB.lean:49).
- **x86 (X1/X2).** G_mem with the read-back of the heap (`call`) and the unchanged s1, s2, NewArgv: the c-ares whole's X2
  generators (`mk_x86_out_gen.py`, `G_mem`, `ReadBackT`) re-aimed, as rows 803/804 re-aimed them for the whole.

## 3. The steps (ESTIMATES in logs)
| step | what | logs |
|---|---|---|
| T | the closed program's top bridge at x86's entry (row 823's `eWv'_eq` already folds the closed term) | 0–2 |
| S12 | typed lift + statics + four-cap Env + the Transfer carrying value and store, by the c-ares whole's s12 generators (mk_cares_whole_s12.py) on W's term | 4–10 |
| S3a | the generic stage-3 rule for a let-bound `ite` with load arms, and its stepper twin, red first | 2–4 |
| S3 | stage 3 over W's 29 blocks (the planner prices each block first: tools/weighted_planner.py) | 6–14 |
| X1/X2 | the value and the output at x86 by G_mem with read-back | 4–8 |
| **total** | | **16–38** |
The c-ares whole's chain took about 175 logs over rows 783–811 at 4.7× W's size BEFORE its generic tools existed; W reuses them.

## 4. The recommendation
**S12 first** (the typed lift is where size and the dispatch's shape first meet a checker), then S3a's rule red first, then
stage 3, then X1/X2. Each stage gets its own predictions before its first build (the row 722 form). Row 823's limits ride with
every stage: two strings, the trusted allocator, ts = [] outside the claim.

## What would show this price wrong
- `⊢₂` refusing the dispatch (then §2's typing reading is wrong, and S12 grows by a checker rule).
- The S12 generators not taking W's term unchanged (W's layout has 12 slots and a tag slot; the whole's has others).
- Stage 3 needing a tag fact after all (a reachable configuration with an out-of-range head through the fault arm).
