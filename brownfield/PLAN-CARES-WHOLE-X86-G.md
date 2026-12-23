# PLAN-CARES-WHOLE-X86-G — STATUS-vir row 801, the x86 stage for the whole of c-ares `ares_create_query`, read from the objects before any Lean

Written 2026-12-06 by the 191st vir head on local branch `brownfield-layer`, after stage 3 closed (RESULTS-CARES-WHOLE-X86-S3D).
**No Lean was run for this page.** Every name below was found by grep in this tree at 948dd41d. The prices are ESTIMATES.

## 1. What the stage proves, in two layers (the writer's model: S2B/X86Fj.lean, then S2B/X86OutFj.lean)
- **X1, the VALUE at x86** (`cares_whole_x86j_value`, X86Fj's `cares_fixed_x86j_value` form): ONE application of
  `S3.B.G.compile_x86_noovf`, then ONE rewrite by S12's `wj_value_typed` (.1, the value). The compiled code does not fault and
  returns query's code, or exits on a resource.
- **X2, the OUTPUT at x86** (row 803/804's form, `G_mem` with the read-back): the done branch also states the CPU's words at
  the heap's cells i < Lc (the query bytes, `heapW …`), at *bufp and at *buflenp. These are the three regions `query_wj`'s PostW
  writes, and S12's Transfer carries all three (`wj_value_typed`'s store half).

## 2. X1's inputs, each already proved
| input | name (file) | note |
|---|---|---|
| typed term, table, statics | `eTyWj`, `Γwj`, `wjTr`, `wj_typedB`, `wj_wfB`, `wj_fnOk` (TypedWj) | |
| ok2 | `wj_ok2` (StaticsWj) | **takes `inRange` of the five int parameters** (dnsclass, type, id, rd, max_udp_size); the writer's `fj_ok2` takes none. X1 gains five range hypotheses |
| hlen, good, hT | `wj_hlen`, `wj_good`, `wj_hT` (StaticsWj) | four caps |
| env | `envRel_cap4` (EnvWj) | four `R.lookup` facts, one per cap |
| in range | `wj_srcInRange_typed` (SrcWj5, today) | Ln's bound from `Placed`, as X86Fj does: `(by have := hpl name Ln hnR; omega)` |
| no fault | **to write**: `wj_noFaultPV`, X86Fj's `fj_noFaultPV` text with the triple `query_wj` | `s1_nostick` over `eWj'` (`wj_frag_eWj'`), `wj_lowerT_link`, `s1_refines` with `wj_frag_typed`; generic |
| value | `wj_value_typed` (TransferWj) | `query_wj`'s hypotheses verbatim (z, hz31, NoZ, hbyte, hLc) |

**The cap order is read, never typed.** The instance list is `[call, buflenp, bufp, name]` (index 0 first:
`wj_lowerT_link`'s `instL 0 [.const (.cap call), …]`). The writer's DriverCall list follows its instance list
(`[name, Ln, q0, Lq]` for `instL 0 [name, q0]`). So the whole's should be `[call, Lc, buflenp, 1, bufp, 1, name, Ln]`, and
the generator must READ it from Γwj's order and check it against the instance list.

## 3. How (the S3b method)
- A GENERATOR ports X86Fj's text: fj→wj names, 2 caps→4, `envRel_cap2`→`envRel_cap4`, the driver list, and `query_wj` for
  `cares_fixed_cvj_value`. The new hypotheses (the five ranges, three more region facts) are written from the source
  theorems' binder lists, by script (a seat card). Then X2 by `tools/mk_x86_out_writer.py`
  re-aimed at three outputs, or `tools/mk_x86_out_gen.py` (row 804's program-agnostic forms).
- Probe first, declared (a seat card): G's hypotheses mention `lower2T Γwj eTyWj []` at statement level only.
  The risk is any elaborator-level evaluation of the 323 KB body inside the G application's unification. `wj_hT` is already
  proved by S12's split design. If the application stalls, take the S12 route: closed facts by `decide +kernel`, links by
  erasure.
- `hbytes`, `hNm`, `hNt` stay hypotheses: the code is 23.6× the largest count that closed (row 799). Discharging them is
  row 802's problem.

## 4. Price (ESTIMATES)
| step | logs |
|---|---|
| X1 probe (declared) | 1–2 |
| X1 pin, green, red | 2–3 |
| X2 (three read-backs) | 2–4 |
| total | 5–9 |

## What would show this plan wrong
- A G hypothesis that the whole cannot meet as stated: for example `wj_ok2`'s ranges with no matching premise in
  `query_wj`. Then X1 carries them as its own hypotheses, which is honest but must be stated.
- A driver list order that differs from the instance list. The generator checks it.
- An elaborator stall in the G application at this size: the S12 finding, and the S12 remedy.
