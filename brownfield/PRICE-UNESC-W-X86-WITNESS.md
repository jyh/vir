# PRICE-UNESC-W-X86-WITNESS — STATUS-vir row 829: a CLOSED witness for the W twin's two x86 statements, priced before any Lean

Written 2026-12-06 by the 202nd vir head on local branch `brownfield-layer`, after row 828 (RESULTS-UNESC-W-X86-X12). **No Lean
was run.** Every figure below is an ESTIMATE by analogy with the c-ares whole's chain (rows 805–811), whose generic halves this
reuses. **DECLARED (the helm's condition, @130,049,419):** under `--in-tag` the caller's pointer array holds TAGS, not
addresses, at x86 too, so the program is not byte-for-byte sudo's caller; every stage below says so.

## Why it is owed
`unesc_w_x86j_value` and `unesc_w_x86j_out` are OPEN: no closed instance applies either, so nothing yet shows their premises
can all hold at once (a seat card; ten driver theorems were vacuous for 18 days). The hardened x86
headline list (`tools/mk_headlines_x86j.py`, every column-0 `theorem …x86j…`) will carry both the next time it is regenerated,
and it will read them OPEN until a library `example` applies each one.

## What carries unchanged (READ: the files named)
| part | the c-ares whole's | generic half (names no program) | the program-specific half |
|---|---|---|---|
| code facts | row 805, CodeWj.lean (70 lines) | BytesBound.lean (`gszB`, `gsz_le`, `bytes_allCode_le`) | `boundWj_lt`, `needMainWj`, `needTblWj`: one `decide +kernel` each over the word program |
| (b) store, layout, machine | row 807 (b), X86WitW4.lean (342 lines) | StoreUnion.lean (k regions = k − 1 unions; no per-pair proof) | the four regions' contents, the layout, the 8 argument words, the two applications |
| (c) the source run | row 807 (c), X86WitW4Run.lean (71 lines) | its GENERIC section: `retAtom`, `endB`, `of_endB` | ONE `endB (run₂ N cfg) = true` by `decide +kernel` |
| (a) the walk (optional) | row 811, X86WitW4Main.lean (35 lines) | — (`okRun` is the stepper's) | ONE `okRun … N s0 = true` by `decide +kernel` |
| ground | row 809, X86WitW4Ground.lean (29 lines) | harness/headline_apps.py at vir master | one library `example` per statement, the application block COPIED (mk_wit_w4_ground.py's form) |

The program-specific halves were each written as a probe and then SPLICED by a generator (mk_bytes_bound.py, mk_wit_w4.py,
mk_wit_w4_run.py, mk_wit_w4_main.py, mk_wit_w4_ground.py). Each generator names the c-ares files, so W gets its own copies of
those generators. Each is under 125 lines.

## What is new for W (READ)
1. **The code facts close for EVERY store, not at one instance.** `eTyUw` has no parameters (the c-ares whole's `eTyWj` has
   five), so `lower2T Γuw eTyUw []` is one closed program. At ilen15 and base0, `hbytes`, `hcanon`, `hNm` and `hNt` are each
   one decision about that program. They can then be discharged in the PARAMETRIC statements as well. A corollary of each
   x86 statement would keep only the store's premises and a layout with `bufN` at least W's need. The c-ares whole could not
   do this.
2. **The store's premises are the W triple's.**
   - `TagsW NewArgv La fa ts`: cells 1..m hold the tags, each 1 or 2, and cell m + 1 holds 0; cell 0 is never read.
   - `ts ≠ []`.
   - s1's and s2's first zeros z1, z2 (`NoZr`, the byte ranges).
   - `sizeW z1 z2 ts = Lc` and `sizeW z1 z2 ts < 2^64`.
   - All four regions are capabilities supplied at entry: the instance list is four `.cap`s (`uw_lowerT_link`), and the heap
     `call` is one of them, as the whole's query buffer is. So (b) has no allocation semantics. The trusted allocator stays
     outside the claim (row 823's limit).
3. **The instance (a recommendation):** ts = [1, 2], s1 = "a", s2 = "b". That gives z1 = z2 = 1, La = 4 (cells 1, 2 the tags,
   cell 3 zero), Lc = sizeW = 4, and call's post "a b" NUL-ended.
   - It is the smallest instance that takes BOTH tag arms of the dispatch.
   - Cell 0 and cell 3 of NewArgv, and s1's and s2's NULs, are zero cells. They are left unwritten (X86WitW4's second shape:
     x86lean's memory reads 0 where nothing was written).
   - An escape (`s1 = "\\a"`) would take the unescape path too. It is a second instance, priced at one more run fact.
4. **The run is unmeasured.** W's term is 0.21× the whole's (68,757 B against 323,692 B, PRICE-UNESC-W-X86 §1). So each
   kernel substitution step should cost about a fifth of the whole's. The whole's run took about 69 s at about 21–22 GB for
   1,789 steps. The step count for W at the instance is UNMEASURED. It includes the sizing loop over ts, two copy loops and
   the tag dispatch at every read.

## The steps (ESTIMATES in logs)
| step | what | logs |
|---|---|---|
| M | ONE interpreter probe (`#eval`, no kernel) at the instance: the source run's step count and the word machine's, under tools/footprint_guard.sh. bf-768's lesson applies: force no address field | 1–2 |
| C | CodeUw: BytesBound's generic half applied to `eTyUw`, for every store, at ilen15/base0. W's needs are measured by the same decisions. A red first: a need one under the measured one | 1–3 |
| B | (b) the four-region store, layout and machine at the instance, by StoreUnion, X86WitW4's form re-aimed. Reds: the layout's (an `env0` past `envTop`) and the store's (call one cell short of sizeW) | 3–6 |
| R | (c) ONE `endB` run fact by `decide +kernel` under the guard. A red on the generic section only, as mk_wit_w4_run.py's (a heavy false decide aborts: a seat card) | 2–4 |
| G | ground: the hardened list regenerated at a sha before the ground (both rows OPEN) and at the ground's sha (both GROUNDED), harness/headline_apps.py at vir master | 1–2 |
| A | (optional) the walk, removing the resource-exit branch at the instance | 2–5 |
| **total** | without A / with A | **8–17 / 10–22** |
The c-ares whole's (a)+(b)+(c) took 16 logs against a price of 6–14, and its code facts 11 more (row 805, where the method was
found). W reuses both methods.

## The recommendation (the seat's, an internal order)
1. **M first.** One probe gives both step counts and their footprints. Choose the fuels from it: about 1.1× each count, as the
   whole's 2,000 against 1,789.
2. **C next.** It is the step that makes W's statements STRONGER than the whole's, because the code facts close for every
   store.
3. **Then B, R and G in that order.** Stop at a measured wall and post it.
4. **A only after G.** It is optional, as it was for the whole.

## What would show this price wrong
- M's step counts far above the whole's 1,789/1,872 (the tag dispatch at every read could multiply the steps). R's memory
  then exceeds the box (footprint, a seat card), and the fallback is a smaller instance (ts = [1]).
- `TagsW`'s "cell 0 is never read" being false at x86 (a load at NewArgv + 0). B's machine would then have to write cell 0.
- The parametric corollary in C needing a layout premise that no generic lemma supplies (`hstub` is a layout's).

## ADDENDUM 1 (2026-12-06, the same head): step M MEASURED by the interpreter (row 830; declared probe bf-925)
At the recommended instance (ts = [1, 2], s1 = "a", s2 = "b"; NewArgv 4 cells 0, 1, 2, 0 at 0x0C000000, call 4 cells at
0x0D000000, s1 at 0x0E000000, s2 at 0x0F000000; attempts/UwRunsProbe.lean, `saltbuild EXIT=0`, 0 errors):
- **The source run stops at a `ret` after 805 steps.** At the stop, call's four cells read `[97, 32, 98, 0]`, which is "a b"
  NUL-ended: the post's `put call ((joinW …).dropLast ++ [0])` at this instance.
- **The word machine stops at `done` after 872 steps**, from the main code, with the four caps' words in Γ's order.
- Both counts are under half the whole's (1,789 and 1,872). The interpreter's footprint read 186 MB at its one sample
  (logs/footprint-bf-925.out, MAX 190,464 KB; the guard's fixed form saw the audit build).
- So R's fuel is about 900 and A's about 1,000. The price's first risk (step counts far above the whole's) did not occur.
  R's per-step kernel cost is still unmeasured.
