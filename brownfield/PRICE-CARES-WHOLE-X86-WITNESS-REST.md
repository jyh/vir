# PRICE-CARES-WHOLE-X86-WITNESS-REST — STATUS-vir row 806: the rest of a CLOSED witness for the whole's x86 statements (no Lean)

Written 2026-12-06 by the 192nd vir head on local branch `brownfield-layer`, after row 805 (RESULTS-BYTES-BOUND). Nothing here is
a prediction.

## Where the witness stands
Row 805 closed four of the five x86 CODE facts of `cares_whole_x86j_value` / `_out` at one instance (`eTyWj 1 1 4660 1 1280`,
ilen15, base0). They are `hbytes`, `hcanon`, and `hNm`/`hNt` under a layout with `bufN ≥ 59`. They re-decide in seconds at
any instance. What a closed witness still needs, read against the template X86WitEj (row 739: a closed witness of a
two-region c-ares statement, about 300 lines from its store to its driver call):
| part | what | template |
|---|---|---|
| (b) store | a concrete store with FOUR regions (name, call, bufp, buflenp), its WF, Placed, CellsInR and pairwise disjointness, and the region facts the statement names | X86WitEj's σZ ⊎ σQ (two regions), `RW_inv`, `wfW`, `plW`, `clW` |
| (b) layout | `Ly` with `Ly.Ok`; live cells = the four regions' scaled words; `bufN ≥ 59`; `hstub` (the stub's return point) and `retc` | X86WitEj's `layW`, `layW_ok`, `liveW_eq`, `retcW`; X86WitAdj's `stubAdj` |
| (b) machine | memory and CPU with the four regions' words and EIGHT argument words, each cap's scaled address and length (CORRECTED in ADDENDUM 1: this read "nine, five ints and four caps" at 00f3d54, but the five ints are the instance's constants, `ofInt` of literals inside `eTyWj`); `DriverCall`; `hlive` | X86WitEj's `memW`, `cpuW`, `driverCall_w`, `hliveW` |
| (c) source run | the finishing run `run₂ N` and its `Steps₂`, the answer's `Atom.eval` | X86WitAdj's `rAdj_eq` (an elaborator `rfl` at 4M heartbeats), `stepsAdj`, `evAdj` |
| (a) the walk | `okRun … = true` for the main side | X86WitAdj's `okAdj` (fuel 2000, `decide +kernel`) |

**No allocation.** T's term has no `alloc` or `free` op (PRICE-CARES-WHOLE-X86's population census). The query buffer is a
capability supplied at entry (the `heapcap` flag), so (b) is a fourth region, not allocation semantics.

## The price
- **(b) 3–5 logs.**
  - Generate the four-region store, layout and machine from X86WitEj by a generator, as tools/mk_cares_versions_wit_j.py
    generated its own.
  - Disjointness grows by pairs: six where X86WitEj has one, and `layW_ok`'s env/stack/buf/cb-versus-live facts grow with the
    region count.
  - A red first for the layout, as the template's.
- **(a) 1–3 logs.** The walk's word-step count at the instance is UNMEASURED. ONE interpreter probe counts it (`stepW` from the
  initial state, no kernel) before any pin. Then `decide +kernel` at that fuel, under tools/footprint_guard.sh.
- **(c) 2–6 logs, the RISK.**
  - X86WitAdj finishes its source run by an elaborator `rfl`. On the whole's 323 KB term, an elaborator `rfl` hung for
    14 min (bf-790).
  - The run's length at the instance is UNMEASURED. The same interpreter probe counts it.
  - The kernel route (a Boolean check of the run's end, decided by `decide +kernel`) needs the configuration's equality to be
    decidable. That is unread.
- **Total 6–14 logs.**
- Choosing the instance: `max_udp_size = 0` skips the OPT path (its memset and record), so the run is shorter. Row 805's
  code facts re-decide at the new instance in seconds.

## Recommendation (the seat's, an internal order)
1. ONE interpreter probe first: the source run's step count and the word machine's step count at a small instance. Use bf-768's
   sizing-context lesson: no address field is forced in the interpreter.
2. Then (b) by a generator, its layout red first.
3. Then (c), and (a) last. Every kernel step runs under the footprint guard (fixed form, first use).
4. Stop at a measured wall and post it, as row 805 did. The whole's x86 statements stay UNGROUNDED until all five parts close.

## ADDENDUM 1 (2026-12-06, the same head): step 1 MEASURED by the interpreter (row 807; declared probes bf-854, bf-855)
At `eTyWj 1 1 4660 1 0` (no OPT path) on the name "a", with call (64 cells), bufp and buflenp (1 cell each) as three more
regions (attempts/WholeRunsProbe.lean):
- **The source run stops at a `ret` after 1,789 steps** (`stepFn₂` iterated by a tail-recursive counter).
- **The word machine stops after 1,872 steps** from the main code, with the four caps' words in Γ's order.
Both runs are on adler's scale: its witness ran the source at fuel 1,000 and the walk at 2,000. So (a)'s fuel is about 2,000,
and (c)'s run is short. (c)'s risk is now the cost PER STEP of substituting into the 323 KB term in the kernel, not the step
count. Footprints read 229 MB and 240 MB (tools/footprint_guard.sh's fixed form, its first exercise; logs/footprint-bf-85x.out).
bf-854 also carried a slip of mine: the second `#eval`'s `open` lacked the namespace of `Γwj` and `eTyWj` (2 errors). bf-855
fixed it.
- CORRECTION (the same head): the (b) machine row said nine argument words (five ints, four caps). The probe's initial state passes EIGHT, each cap's scaled address and length. The five ints are constants of the instance. The row is corrected in place, and no other copy exists (`git grep -F NINE` over brownfield/*.md and STATUS-vir).

## ADDENDUM 2 (2026-12-06, the 193rd head): (b) DONE; ADDENDUM 1's step counts were measured at the wrong call region
- **(b) DONE** in 7 logs (the price said 3–5): RESULTS-CARES-WHOLE-X86-WIT4 (pin 516b0526; 5 of 6 HOLD, P2 FALSE in a log-only
  clause). The GENERIC StoreUnion and X86WitW4 apply `cares_whole_x86j_value` and `_out` to all 34 premises at
  `eTyWj 1 1 4660 1 0` on "a". The source run is the only hypothesis left.
- **ADDENDUM 1's call region is not the statement's.** The probe gave call 64 cells. The statement's `hLc` fixes it at
  z + 18 = 19 at this instance (RedS, bf-862, reds both applications). The 1,789 and 1,872 step counts are therefore
  UNMEASURED at σ4. (c) begins with one interpreter count at σ4.
- **(a) is not a premise of either statement.** It strengthens the result by removing the resource-exit branch
  (X86WitAdj:111). It is optional for c-ares.

## ADDENDUM 3 (2026-12-06, the 193rd head): ALL of it done; the "stay UNGROUNDED" lines above are superseded
- (c) RESULTS-CARES-WHOLE-X86-WIT4-RUN (4 logs) and (a) RESULTS-CARES-WHOLE-X86-MAIN (5 logs): at `eTyWj 1 1 4660 1 0` on "a", both statements are CLOSED and their main side holds (no resource exit). The harness reads both GROUNDED (RESULTS-HEADLINE-WHOLE-GROUND). (a)+(b)+(c) took 16 logs against 6–14.
- ONE copy of the old claim is left on purpose: the GENERATED docstring of Brownfield/S2B/X86Wj.lean (tools/mk_cares_whole_x86.py, "there is no closed witness (row 802)"). Rewriting it rebuilds every module that imports it, the 22 GB source run included. It is named here so that a reader who meets it finds the correction.
