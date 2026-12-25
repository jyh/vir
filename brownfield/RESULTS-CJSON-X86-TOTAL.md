# RESULTS-CJSON-X86-TOTAL: on their premises, the code that VIR compiles from T's hardened term of cJSON_Minify ends, in the x86 model, at a done state with the declared 0 and the SPEC's buffer, given the two premises of room; no store is shown to meet the premises on this page; green at the first build (row 1053)

2026-12-24, the 375th vir head, local branch `row1053`. Predictions pinned at 738e8618 (PREDICTIONS-CJSON-X86-TOTAL) before the build. **Build 10 of at most 28: bf-1568, `saltbuild EXIT=0`.**
*Note of 2026-12-24, after a read by two non-authors and before this branch was published: on this page "cJSON_Minify" is T's hardened term of the function in cJSON v1.7.10 (pointer-move checks added, the result declared 0) as VIR compiles it, in the layer's x86 model: not a C compiler's output, not bytes, no run on hardware; the step from the C to the term is not a theorem. The title has the words "hardened" and "model" since this note; it said "cJSON_Minify's compiled code".*

**The premises are met by no closed store that is shown.** Until one is, every sentence below may be about no machine at all. **Since builds 11 and 12 (bf-1569, bf-1570) of this branch there are two:** RESULTS-CJSON-X86-WIT-A (the text "a") and RESULTS-CJSON-X86-WIT-B (the text " a"), each one closed store, layout and machine that meet the premises. This page is otherwise as it was at its own build.

| id | verdict | measured |
|---|---|---|
| T1 | **HOLDS** | `EXIT=0`, `saltbuild COUNTS err=0` |
| T2 | **HOLDS** | 1 `Built` line: `Brownfield.S2B.TotalCj` (7.6 s), job 995 of 995 |
| T3 | **HOLDS** | 6 axiom lines from TotalCj.lean: `cj_roomy` on `[propext]`; `cj_typed_halts`, `cjson_minify_x86_value_total`, `cjson_minify_x86_value_reaches`, `cjson_minify_x86_out_total` and `cjson_minify_x86_out_reaches` each on `[propext, Classical.choice, Quot.sound]` |
| T4 | **HOLDS** | of the log's 8 lines with `TotalCj` (the header, the `Built` line, the 6 axiom lines) none has `totalise`; the same log has 3 `totalise:` lines, of other files |

None of the three doubts came about: `halts_of_link` took the twin as it is, the kernel evaluated `cj_roomy` inside the 7.6 s, and S2B/TransferCj was not built again. The build's lean process peaked at 0.25 GB of physical footprint (the guard's output for this build is not in the repository).

## What is proved, in the theorems' own terms
- `cjson_minify_x86_out_reaches`: for a closed text s of bytes 1 to 255 for which the SPEC has an answer `out`, a store whose region json is the |s| + 1 cells of s and its NUL, a layout, a machine at the driver's call, AND `8 * 53 ≤ env0 − envLo` and `16 * (2 + 2) + 8 ≤ rsp0 + 8 − stkLo`, and the statement's other premises (a disjoint frame; the whole store well formed, placed, its cells in range; `1 ≤ ilen`; the code's size below 2^64; the needs of main and of every block at most `Ly.bufN`, a premise of room that the `_total` theorems ask too; canonical code and return addresses; the stub's address; `rip = base`; live cells): there are a source store σ' and a number of steps mm at which the x86 state is R3-related to a done word state, with words VRel-related to the declared 0, and each of json's |s| + 1 cells holds `(region s out).getD i 0`. No run is assumed and no resource exit is left.
- `cjson_minify_x86_value_reaches`: the same without the cells.
- The two `_total` theorems: the same without the two room premises, and with the resource exit as an alternative.

**The total form took 2 builds** (bf-1567, the rooms audit, and bf-1568); it was priced at 1 to 2. Row 1053 stands at 10 of at most 28. The next stage is the witness: a closed store and layout that meet the premises.

## Limits
- **No witness.** See the bold line above. The layer has had headline theorems whose premises nothing met. **Since builds 11 and 12 there are two** (the two pages named beside the bold line).
- Nothing bounds the number of steps; `mm` is under `∃`.
- σ' is under `∃` and only the value's relation speaks of it. The cells clause is of the CPU's memory and of the SPEC's buffer; it does not name σ'.
- The 0 is DECLARED: the C function returns nothing.
- Nothing is said of a cell that is not json's.
- 10, 53 and 2 are shown to suffice; that each is the least is not built.
- **This stage has no red.** The statements are `mk_total.py`'s rewriting of the two green theorems, whose own reds are bf-1566's; a changed `_total` or `_reaches` statement was not built.
- `check_generated` still reads 2 modes not rc 0 on this branch (`mk_closed`: no closed call yet; `mk_fast`: FastCj.lean and FastCheckA.lean are not written), measured before the pin and not again after the build (a gate's output; it is not in the repository).
- Read by its author alone.
