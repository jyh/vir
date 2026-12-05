# STATUS-vir row 728: land X86WitZv on the MAIN side — a PRICE (no Lean)

Written 2026-12-05 by the 173rd vir head on local branch `brownfield-layer`, while row 727's first build (bf-460) waited on the
heavy-job lock. Nothing here is a prediction; row 728's PREDICTIONS file is pinned before its first Lean.

## Why
Row 725 closed `cares_size_x86_value` at the name "a" (Brownfield/S2B/X86WitZv.lean, `cares_size_x86_closedZ`), but the
theorem's conclusion is a DISJUNCTION: the x86 run is R3-related to a word run that ends `done` with the value z + 2, OR some
word state reached from the start has a reason to return RES (`S3.ResWhy`) and the machine returned RES (`S3.ResExit`). The
witness does not say which side holds. Row 725's text promised the main side; the price and the pin excluded it (RESULTS-CARES-
SIZE-X86-WIT, "NOT MET"). The claim this row would add: **at "a", the compiled size function returns 3 as a word.**

## What exists (read at 6ed69d7)
- `S3.resWhy_false` (s3/S3/ResFree.lean:265) closes the RES side for every run, from the layout's room alone, BUT only for an
  EMPTY table (`WN [] n …`). It does not apply here: cares_size_fixed is `.app (.code true body) …`
  (Brownfield/TL_cares_size_fixed_mcv.lean:13), a recursive code, so its table has one entry and a table call can push a frame.
- `WN.det_stuck` and `WN.from_stopped` (Brownfield/S2B/S2B.lean:90, :104; compiler/VIRC/S2.lean:88, :102): determinism of the
  word machine, stated against a stopped end state.
- `runW` (compiler/VIRC/Lower2.lean:96): the word run by evaluation, returning only the `WSt`; the compiler's own checks run it
  by closed `decide` (`run_call` through a table, `run_fault` with a capability). No theorem ties `runW` to `WN` (census
  `git grep 'theorem (WN\.|wn_|…runW…)'`, 6 hits, none a bridge; row 686 named the same gap).
- `scaleMem` (Brownfield/S2B/LoaderB.lean:16) is a function over `σ.H.lookup`; X86WitZv's `run₂ … := rfl` and its `decide`d code
  facts already reduce σZ's lookups and `lower2T Γz eTyZ []` in the kernel.
- The room: `layZ` has env0 − envLo = 0xFFF0 bytes (8,190 words) and rsp0 + 8 − stkLo = 0x10008 bytes (about 4,095 frames). The
  word run at "a" walks two bytes, so no reached state is expected to come near either bound.

## The route: determinism by evaluation, then a finite check
| step | what is new | logs |
|---|---|---|
| M1 | generic, in a new file Brownfield/S2B/WRunDet.lean: `runWS tbl : Nat → WSt × WMem → WSt × WMem` (runW keeping the memory, stopping at `none`); `WN.eq_runWS : WN tbl j s W → W = runWS tbl j s` (induction on WN); `runWS_stop : stepW tbl (runWS tbl K s) = none → K ≤ j → runWS tbl j s = runWS tbl K s`; `noRes_of_runWS : stepW tbl (runWS tbl K s) = none → (∀ j ≤ K, ¬ ResWhy L (runWS tbl j s).1) → ∀ j W, WN tbl j s W → ¬ ResWhy L W.1`; a `DecidablePred (S3.ResWhy L)` instance (EnvOver and StkOver are Nat inequalities) | 1–2 |
| M2 | the instance, Brownfield/S2B/X86MainZv.lean: K for the run at "a" (measured by the first build's `#eval`, then fixed); the stop fact and `∀ j ≤ K, ¬ ResWhy layZ …` by closed `decide`; `cares_size_x86_mainZ : ∃ mm ws m', S3.R3 CZ PZ layZ (.done ws, m') (X86.runP PZ mm cpuZ) ∧ VRel … (valOf (.const (.bits .w64 3))) ws`, from `cares_size_x86_closedZ` with the right disjunct refuted | 1–3 |
| M3 | the pinned red: K − 1 in the stop fact (the word state at K − 1 still steps), one error at its line, derived from the file before the red runs | 1 |
| | **total** | **3–6** |

## The risks (each one a measured wall if it fires, written as a finding)
1. The kernel evaluates `runWS` through `lower2T`'s term and `scaleMem`'s Finmap lookups at every j ≤ K, so the check is
   quadratic in K. The rule: count first (M2's `#eval`), then bound; split the range if one `decide` aborts.
2. `decide` needs the ResWhy instance to reduce in the kernel; an instance built by `cases`/`unfold` does, one built by `simp`
   may not. If it does not, a Bool `resWhyB` with a one-line soundness lemma replaces it.
3. Width: the value is `BitVec.ofInt 64 (1 + 2)`; state the landing at the theorem's own `z + 2` form (a seat card).

## What the landing would not say
It is one input ("a"), one layout (`layZ`), one store. The general fact (the RES side never fires for cares_size_fixed under
some room bound for every name) needs a frame bound for table calls, which `resWhy_false` does not give; that is a separate
row, not priced here.
