# STATUS-vir row 724: GROUND the brownfield x86 chain — a census, then a PRICE for one closed witness (no Lean)

Written 2026-12-04 by the 172nd vir head on local branch `brownfield-layer`, after row 722 (RESULTS-CARES-VERSIONS-X86). Nothing
here is a prediction; row 725's PREDICTIONS file is pinned before its first Lean.

## Why
A kernel-checked theorem says only what its statement says. On the O95 side, ten published driver theorems were VACUOUS for 18
days (their premises held for no program), and no instance had ever discharged them. Every brownfield x86 theorem takes the x86
calling premises as HYPOTHESES: a layout `Ly` with `Ly.Ok`, `S3.DriverCall Ly ρ₀ (scaleMem (σ ⊎ σf)) cpu`, the code-size and
buffer facts, canonical addresses, the stub's return point, and `hlive` (every live cell of the store lies in `Ly.live`).
`cares_versions_x86` applies four such theorems and discharges none of those premises.

## The census (measured): 32 of 32 UNGROUNDED
`python3 -I harness/headline_apps.py --sha 3ff6128 --list brownfield/HEADLINES-BROWNFIELD-X86.tsv` (the instrument's selftest
read 25 arms, 0 failed, in the same session). The list is every column-0 `theorem` whose name contains `x86` under
brownfield/Brownfield at 3ff6128 (`git grep -E`, 32 rows; HEADLINES-BROWNFIELD-X86.tsv). Output:
logs/ground-brownfield-x86-3ff6128.out.
- **UNGROUNDED 32** (no chain of applications through the list reaches a closed probe or an `example`); GROUNDED-UNLOGGED 0;
  OPEN 0. No application at all, library or probe: 17. SKIPPED 19 files, every one a red in attempts/ that redeclares its
  theorem's name (a mutant copy, not a witness).
- The instrument's limits (printed beside its table): text, not elaborated terms; the population is the list's search directory
  (brownfield/) only; brownfield has no `probes/` directory, so a witness here can ground only as a library `example`.

## What exists (read at 3ff6128)
- **Row 521/526/527, the memory-free `u32_add` and `land`** (Brownfield/X86Concrete.lean 234 lines, X86Witness.lean 58,
  X86Land11.lean 56, X86LandAll.lean 132): a concrete layout `layU` with `layU_ok` (all 18 fields), `cpuU`, `driverCall_u :
  DriverCall layU [] m cpuU` for every m, the code facts by closed `decide` (land at (1, 1): 13,280 bytes in 13 s), canonical
  addresses by `canonical_of_lt` and `asm_at_le`. `land_x86_run11` discharges EVERY compiler premise at one input; only the
  finishing source run and `Atom.eval` remain as hypotheses. The instrument still reads it UNGROUNDED, because those two remain.
- What does NOT transfer: `layU.live` is `fun _ => False` (no live memory) and `driverCall_u` takes NO argument words. An S2B
  instance with a capability argument needs both.
- What exists for the run: `run₂` and `run₂_steps` (l2/VIRL2/Step2.lean :36, :75): a source run by evaluation, with
  `Steps₂ c (run₂ n c)` proved for every n.

## The witness, at the smallest capability-taking instance: `cares_size_x86_value` at the name "a"
(name bytes [97, 0], z = 1, Ln = 2, fn = byteF; T's term has 4 blocks, 1 load, no store; the L2 facts hz0 … hz63 are closed
`decide`s, as row 709's closed instance did for `cares_versions`.)
| step | what is new | logs |
|---|---|---|
| W1 | a concrete store σZ, one region at name (Ln = 2, cells 97, 0), σf empty; WF, Placed, CellsInR, Disj, the lookup; the source facts | 1 |
| W2 | `layZ`: layU with `live` = the region's scaled words; `layZ_ok`: the 13 unchanged fields by layU's proofs, the five live fields (env/stk/buf/cb disjointness, `Sep`) re-proved; a red first (a live word inside env) | 2 |
| W3 | `cpuZ`: memU plus the region's words at their scaled addresses and the two argument words at env0; `DriverCall layZ [scaleLay name, 2] (scaleMem σZ) cpuZ` (its new fields: `rep`, `words`, `hi`); a red first | 2 |
| W4 | the code facts for eTyZ at ilen15 and base0 (bytes, the two buffer needs, the stub, hcanon) by the land11 pattern, and `hlive` | 1 |
| W5 | the application: every premise discharged; only the finishing run and `Atom.eval` left (land_x86_run11's level); its red | 1–2 |
| W6 | CLOSED: the finishing run by `run₂ N` and `run₂_steps`, the answer by `decide`, so the conclusion is reached with no hypothesis: the instrument's GROUNDED | 1–2 |
**Total 8–10 logs**, inside row 725's bound of 10, at its top. Risks: W4's byte count by `decide` (land's was 13 s; eTyZ's code
is larger, so a timeout would move it to land-all's structural method); W6's kernel cost on T's term (`run₂` over the typed
instance's steps at one input; the bf-318 kernel-recursion card applies).

## What it would NOT give
- It shows the premises are jointly SATISFIABLE at one input: the theorem is not vacuous. It does not show which disjunct the
  machine takes (DONE with the related value, or the resource exit): that needs the x86 run executed (`runP` evaluated), which
  is not priced here.
- One function at one input. The other three c-ares functions and the corollary would each need their own instance (the writers
  add a second region and a store), each smaller once W1–W4 exist.

## Recommendation (the seat's, an internal order)
Take row 725 at W1–W6 in that order, pinned before any Lean, at P2 and never ahead of a runnable O95 row. If W4 or W6 exceeds its
step's logs by two, stop there and post the measured wall with what the instance already shows (W5's level).
