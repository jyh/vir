# PRICE-MUSL-DN-X86-WITNESS — STATUS-vir row 852: a CLOSED witness for musl's two x86 statements, priced before any Lean

Written 2026-12-07 by the 218th vir head on local branch `brownfield-layer`, after row 851 (RESULTS-DN-X86-X12). **No Lean was
run.** The instance's figures are measured by a script over Brownfield/GreenDnJ.lean (below); every log count is an ESTIMATE by
analogy with the W twin's chain (rows 829–831), whose actuals are read from its RESULTS files. PRICE-MUSL-DN-X86 §3 priced this
stretch at 7–14 logs (M C B R G) and 2–5 (the walk). **ASSUMED (B1, T's ONE-REGION rule), with every result:** end and src are
offsets into base's region within its length.

## Why it is owed
`dn_x86j_value` and `dn_x86j_out` are OPEN: no closed instance applies either, so nothing yet shows their premises can all hold
at once (a seat card). The hardened x86 headline list (`tools/mk_headlines_x86j.py`) will carry both at
its next regeneration and read them OPEN until a library `example` applies each one.

## The W twin's actuals (read from its RESULTS files; PRICE-MUSL-DN-X86 §0's table)
| step | W's file | W's logs | W's figures |
|---|---|---|---|
| M | attempts/UwRunsProbe (row 830, ADDENDUM 1 of PRICE-UNESC-W-X86-WITNESS) | 1 | source run 805 steps, word machine 872, 186 MB |
| C | CodeUw.lean (RESULTS-UNESC-W-X86-CODE) | 3 | built 3.4 s, no raised heartbeats; for EVERY store |
| B | X86WitUw.lean (RESULTS-UNESC-W-X86-WIT4) | 4 | built 2.5 s; one new generic lemma, `region_setW` |
| R | X86WitUwRun.lean (RESULTS-UNESC-W-X86-WITRUN) | 3 | `endB (run₂ 900 cfgUw)`, 12 s at 3.9 GB |
| G | X86WitUwGround.lean | 1 | the four rows GROUNDED |
| A | X86WitUwMain.lean (RESULTS-UNESC-W-X86-MAIN) | 4 | `okRun` at fuel 1000, 2.9 s at 0.4 GB |
| **total** | | **16** | |

## The instance: S1b's D4, measured (script over GreenDnJ.lean: `msgD4`, `destD4`, `endD4`, `srcD4`, `spaceD4`)
- base: 11 bytes `[3, 192, 5, 1, 1, 128, 0, 5, 192, 5, 5]`, 10 nonzero, the largest 192 (two compression pointers and the byte
  128 that row 843 chose D4 for). dest: 2 cells `[170, 170]`, a CONSTANT fill. end 11, src 4, space 2. B1, SpaceOK and MsgLen
  hold (the script checks each). Its spec returns 3 and writes `[128, 0]` (S1b's `runD4`, by `decide +kernel` over the IR).
- **S1b's stores sit at base 0 and dest 11; an x86 witness needs placed, live addresses** (W's sit at 0x0C000000 … 0x0F000000).
  So D4's CONTENTS are kept and its ADDRESSES move; `runD4` does not carry over (it is about the IR at 0 and 11), and step R is a
  new kernel run of the TYPED instance at the new addresses, in W's form.
- **Step counts: one datum, of a different machine.** GreenDnJ's D4 comment records T's own interpreter DONE at step 600. The
  ⟶₂ source run and the word machine are UNMEASURED; step M measures both.

## What is new for musl (READ)
1. **The code facts hold at ONE instance, not for every store.** `eTyDn en src space` has three parameters, which reach the
   MAIN code as immediate words (S2B/ConstIrr.lean's header: `lower2T`'s table is the closed twin's, its code is NOT). So step C
   is CodeWj's form (`eTyWj 1 1 4660 1 1280`): `hbytes`, `hcanon`, `hNm`, `hNt` decided at `eTyDn 11 4 2`, ilen15, base0. W's
   `_code` corollaries (X1/X2 with seven premises gone, every store) have no musl analogue at this price.
   - **Option C′ (not recommended now):** every-parameter code facts, by a code-shape lemma family beside ConstIrr (the main
     code of the instance equals the twin's up to immediate words; bytes, needs and canonicity read only the shape). It is new
     generic Lean with no precedent here: priced 3–6 logs, after G, as a strengthening.
2. **Two regions, not four:** one union (StoreUnion), base by 10 `region_setW` over a zero fill, dest by `region_fill` at 170 with
   no `setW`. The machine writes 12 nonzero cells and 4 argument words (W: 4 cells, 8 words). `Bytes base 11 fb` is a decision at
   the instance.
3. **The value is DnClaim's 32-bit return, 3; X2's read-back is dest `[128, 0]` and base unchanged** (W's was `(true, 0)` and
   "a b").
4. **The run's cost is unmeasured.** The term is 1.39× W's (TL 95,549 B against 68,757 B, PRICE-MUSL-DN-X86 §1); W's R took
   12 s at 3.9 GB for 805 steps. D4 walks a compressed name with two pointer jumps, so its step count is the risk.

## The steps (ESTIMATES in logs)
| step | what | logs |
|---|---|---|
| M | ONE interpreter probe (`#eval`, no kernel) at D4's contents at placed addresses: the ⟶₂ run's step count and the word machine's, under tools/footprint_guard.sh; no address field forced (bf-768) | 1–2 |
| C | the code facts at `eTyDn 11 4 2` (CodeWj's form; tools/mk_bytes_bound.py or mk_code_uw.py re-aimed). A red: a need one under the measured one | 2–3 |
| B | the two-region store, layout and machine at D4, X86WitUw's form re-aimed (mk_wit_uw.py); X1 and X2 applied with every premise but the run. Reds: the layout's (env0 one word high) and the store's (one changed byte against the region's contents) | 3–5 |
| R | ONE `endB (run₂ N cfg) = true` by `decide +kernel` under the guard, N about 1.1× M's count; a red at fuel 1 on the generic section's form | 2–4 |
| G | the hardened list regenerated before the ground (both musl rows OPEN) and at it (both GROUNDED), harness/headline_apps.py at vir master | 1–2 |
| A | (optional) the walk at fuel about 1.1× M's word count, removing the resource-exit branch | 2–4 |
| **total** | without A / with A | **9–16 / 11–20** |
PRICE-MUSL-DN-X86 §3's 7–14 + 2–5 = 9–19 stands as the range; this page moves its low end up by 2 (C and B each have W's
measured cost as their floor).

## The recommendation (the seat's, an internal order)
1. **M first** (row 853): one probe gives both counts and their footprints; R's and A's fuels come from it.
2. **C, then B, R, G** in that order, each with its own predictions before its first build, each generator re-aimed from W's
   (not edited). Stop at a measured wall and post it.
3. **A after G**, as for W and the c-ares whole. C′ only if the Monday read or the helm asks for every-parameter facts.

## What would show this price wrong
- M's ⟶₂ count far above W's 805 (the pointer jumps re-enter the outer walk): R's memory then passes the box (a seat
  card), and the fallback is a smaller D-instance (D1–D3, rows 841–842; D4 is the one chosen for the byte ≥ 128).
- The machine's cells: x86lean's memory reads 0 where nothing was written, so only nonzero cells are written; a load of a ZERO
  cell of base (msgD4's cell 6) through a path the layout does not cover would show as a B red.
- `hNm`/`hNt` at the instance needing raised heartbeats (CodeWj needed 4,000,000; CodeUw none): C's price then holds, its build
  time does not.

## LIMITS
- One instance (D4's contents at moved addresses). The parametric statements keep their premises.
- The log counts are estimates from W's actuals; the D4 figures are measured by script, not by Lean.

## ADDENDUM 1 (2026-12-07, the same head): step M MEASURED by the interpreter (row 853; declared probe bf-979)
At D4's contents at base 0x0C000000 (11 bytes) and dest 0x0D000000 (2 cells of 170), `eTyDn 11 4 2`
(attempts/DnRunsProbe.lean, GENERATED by tools/mk_dn_runs_probe.py from GreenDnJ's D4 lines, no byte typed; `saltbuild EXIT=0`,
0 errors in both orders, 0 `sorry`; 10 s wall by `date` around the call):
- **The source run stops at a `ret` after 575 steps.** At the stop, dest's two cells read `[128, 0]`: S1b's `runD4` output
  (the spec's write) at the moved addresses.
- **The word machine stops at `done` after 601 steps**, from the main code, with the two caps' words in Γ₀'s order.
- Both counts are under W's (805 and 872), so the price's first risk did not occur. GreenDnJ's comment (T's interpreter, DONE at
  step 600) counts a third machine and matches neither exactly.
- The interpreter's footprint read 149 MB at its one sample (logs/footprint-bf-979.out, MAX 152,576 KB).
- So R's fuel is about 650 and A's about 700 (W's ratios, 900/805 and 1000/872). R's per-step kernel cost is still unmeasured;
  W's was 12 s at 3.9 GB for 900.
- Step M took 1 log (priced 1–2).
