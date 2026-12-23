# STATUS-vir row 536: T checks a moving pointer slot when it is STORED — scored (PREDICTIONS-T-MOVECHK MC1–MC10)

Scored 2026-12-01 by the 118th vir head on local branch `brownfield-layer`. The predictions (ff2ce42) precede every fixture, tool,
T change and proof of this row. The writer is also the builder. **A non-author read is OWED.** Nothing is pushed.

## The result
- **T under `--movechk`** (tools/llvm2s1.py at 9ee0d7d) turns a store of a gep of a moving slot's own pointer into
  `ite (o' = 0) K (load [cap, o' − 1] K)`. Off by default. 20 lines of T outside the selftest arm.
- **adler32_z's term under the flag** (TL_adler_mc.lean) changes in exactly its four moving blocks, and agrees with native on
  403/403 inputs.
- **Both claims re-close on the new term** (bf-129, `saltbuild EXIT=0`, three axioms), with statements equal to the old ones.
  - `Brownfield.MC.adler_safe` (the price's adler_safe_mc): adler32_z on TL_adler_mc never faults, and the region is unchanged.
    Every load is in the region, **and now every pointer stored into buf.addr lies in [0, L]**, the region one past the end
    included (C's rule for the object). The theorem holds for every L ≥ len, and the stored offsets depend on len only, so at
    L = len this is READ-530 F1's bound, [0, len], STATED by the term the Triple covers.
  - `Brownfield.MC.adler_value` (adler_value_mc), with adler_value1 and adler_value_short: zlib's Adler-32 on the new term.
- The port needed ONE lemma beyond the sed map: `b18body`, one DO16 trip per declaration, for the heartbeat wall (MC7). Its
  mutant (the probe at o') is red in exactly the four declarations that step a probe (MC8).

## Scores
| id | measured | verdict |
|---|---|---|
| MC1 | `tools/check_t_movechk.py` on T at 17114e9 (no movechk parameter, so its default term): mc_out and mc_neg ACCEPTED and FINISH in all 8 modes, reading cell 1 (48) and cell 0 (11), where C's rule expects a fault: **16 DIFFER, rc 1**. mc_edge finishes at cell 15 (54) in all 8 modes: AGREE. | **HOLDS** |
| MC2 | The same tool on T at 9ee0d7d: mc_out sticks at `load index fault p=0 i=19`, mc_neg at `… i=-2`, mc_edge reads cell 15, in all 8 modes: **24 AGREE, 0 DIFFER**, rc 0. The selftest reads `0 arms failed` with A18. RED BACKWARDS: the selftest on a one-line mutant with the probe never emitted (`if not movechk …:` → `if True:`) reads **16 arms failed**, all A18 (mc_out and mc_neg × 8 modes). | **HOLDS** |
| MC3 | `diff_t_versions.py` (17114e9's T against 9ee0d7d's): **28 files × 8 modes = 224 runs (140 accepted by the old T); 0 differ**. Control: the C1 mutant of the new T (READ-531 F3's sed) as NEW: 24 differ (the three fixtures × 8 modes), rc 1. | **HOLDS** |
| MC4 | `check_t_movechk.py --census` at 9ee0d7d: **34 files × 8 modes = 272 runs (176 accepted, 40 with a moving slot); 40 differ; 0 mismatches**. Also 0 mismatches at 6bd65f9. | **HOLDS** |
| MC5 | `check_t_movechk.py --adler`: 31 dispatcher bodies, layout equal. **At 6bd65f9 FIVE tags differed: 0, 11, 18, 24, 27.** Tag 0 (entry) differed because the BASE store `store ptr %buf, ptr %buf.addr` went through the moving-slot branch and got a dead probe, `ite (0 = 0) …`. The pinned design probes only "a store of a gep into its own moving slot". T now asks `self_move` (9ee0d7d), and the tags are **exactly 11, 18, 24, 27** (while.body, do.body, while.body109, while.body180). | **FALSE as first measured** (an implementation slip against the pinned design); HOLDS at 9ee0d7d |
| MC6 | `run_diff_adler.py --movechk` (seed 20261201): **403/403 agree** (23 of 23 with len ≥ NMAX); flag off, 403/403 as before. MUTANT (probe at o', one-line sed `('prim', 'sub', [o2, ('int', 1)])]` → `o2]`): **23/403 agree**. Every one of the 380 inputs with len ≥ 2 differs, each stuck at a load fault at i = len. The 11 with len = 0 agree, **and so do the 12 with len = 1**: the len == 1 path never moves buf (no `buf++` in block 1), which the price itself says. The prediction's "every input with len ≥ 1" is wrong at len = 1. | **403/403 HOLDS; the mutant clause FALSE at len = 1** (a prediction error; the mechanism is confirmed on all 380 inputs that move) |
| MC7 | TL_adler_mc.lean (T at 9ee0d7d; the same command flag-off regenerates TL_adler.lean byte for byte) built (bf-125). **bf-125 RED, one error:** GreenAdlerMC:202:45, b18's SECOND DO16 trip (`vrun` in the succ case) hit the default 200,000 heartbeats; the zero case in the same declaration passed. The probe adds an `ite` and a load per trip, and that tipped the declaration over the wall bf-115 met in V3. **The fix is the per-trip lemma `b18body`** (as V3's `x18body`): 15 lines in and 4 out against the sed map, no limit raised. bf-127 then had ONE error of my own, a parse slip (b18's docstring left directly above b18body's, GreenAdlerMC:187:49); every proof closed there (adler_safe's axioms without sorryAx). **bf-129 GREEN:** EXIT=0, 0 errors in both orders; `Brownfield.MC.adler_safe` on [propext, Classical.choice, Quot.sound]. Its statement equals adler_safe's after `Brownfield.MC.` → `Brownfield.` (`tools/check_mc_statements.py` on bf-131's prints; the control without that rule differs on every pair). **0 lines changed** in Stepper, StepperV, Green, AdlerSpec, GreenAdler, V1–V4 or TL_adler (`git diff --quiet 17114e9 HEAD` rc 0; control: GreenAdlerMC rc 1). | **FALSE as written** (one non-sed lemma, for heartbeats per declaration); the claim is GREEN |
| MC8 | `attempts/MovechkMut.lean`: the MC6 mutant's term with GreenAdlerMC's proof under the same sed (verified: its proof part equals GreenAdlerMC under `tl_adler_mc → tl_adler_mcmut`, `Brownfield.MC → Brownfield.MCmut`). **bf-130 RED, 4 errors, in exactly b26, b10, b23 and b18body**. Each is "Application type mismatch" at the jump: vrun stopped at the probe load, whose bound o' < L fails when len = L. **0 errors in any other declaration.** b18's probe lives in b18body since MC7's fix, so "b18" reads "b18body". Before the fix, bf-126 erred in b26, b10, b23 and b18, b18 confounded by bf-125's timeout. bf-128 had the same four plus the parse slip. | **HOLDS** (on bf-130; b18 → b18body by MC7's fix) |
| MC9 | GreenAdlerV1MC … V4MC are the sed map and nothing else (`sed -f tools/movechk_port.sed V_k \| diff - V_kMC`: 0 lines, k = 1..4). bf-129 builds them: `Brownfield.MC.adler_value1`, `adler_value_short` and `adler_value` are each on [propext, Classical.choice, Quot.sound], and all three statements equal the old ones after the map (check_mc_statements: 4 pairs, 0 failures). | **HOLDS** |
| MC10 | **7 Lean builds (bf-125 … bf-131) ≤ 10**, all `ticket P2`, each on committed sources (5a1ff85; fac2a39; 8228a4f; b1230dd). They split as 1 green (bf-129), 2 reds of the port (bf-125 heartbeats, bf-127 the parse slip), 3 mutant runs (bf-126, bf-128, bf-130, the last the clean one) and 1 statement print (bf-131). Home-path hits: 2, both LEAN_PATH traces in red logs (bf-125, bf-127), redacted by the card's recipe before any `git add`; 0 after. T: `git diff --stat 17114e9 9ee0d7d -- tools/llvm2s1.py` is 43 insertions and 4 deletions. 23 of the insertions are the selftest (arm A18 and its `import itertools`), so **20 lines** outside it, 4 of them replacing old lines. | **HOLDS** |

## Row 536, whole
- **Files:** TL_adler_mc.lean (49,276 B against TL_adler's 44,591: each moving block's tail appears twice) and the five MC files
  (874 lines; GreenAdlerMC carries the one non-sed lemma). No library line moved.
- **Scores:** MC1–MC4, MC8–MC10 HOLD. MC5 FALSE as first measured, an implementation slip fixed to the pinned design. MC6's
  mutant clause FALSE at len = 1, a prediction error. MC7 FALSE as written, a heartbeat wall paid with one per-trip lemma.
- **New rules:** none in Stepper or StepperV; one per-trip lemma in the proof file (`b18body`).
- **The bound READ-530 F1 asked to have STATED is now carried by the term:** a pointer stored outside the region [0, L] is a
  fault, and `Brownfield.MC.adler_safe`'s Triple rules every fault out (at L = len, [0, len]).

## What this does NOT claim
- That T is correct. T stays untrusted; the proofs are about the terms it prints.
- That pointers formed but never STORED are checked. T's C1 accepts a gep only when it is stored back into its own slot, and any
  other gep of a gep is refused. If C1 widens, the probe must widen with it.
- Anything about RefuteAdler or RefuteAdlerV on the new term. They were not ported (the design section says why).

**What would show this file wrong:** a figure that does not re-drive from the committed tools at the shas named, or a mutant that
is not the one-line sed named.

## Addendum 1 (2026-12-01, the 119th vir head): evidence's non-author read (READ-536, bus @118,528,367)
- **Verdict: CONCUR** on row 536 at f66750d. No MED, no LOW. Read cold from git objects; no Lean built by the reader. MC1–MC10
  re-drive as scored.
- The three asks:
  - (1) **YES**, read at the Lean text, not through T. Tags 11, 18, 24 and 27, and only those, carry one probe each; the probe's
    value is never read; unwrapping each gives the old block byte for byte. Both TL files regenerate byte for byte at 9ee0d7d.
  - (2) **YES, with one limit.** bf-130's 4 errors are b26, b10, b23 and b18body, each at `refine jA … rfl rfl`, and the
    mutant differs from the green input only at the four probe atoms. LIMIT: the log prints no stuck goal, so "stopped at the
    probe" is a difference argument, not a goal display.
  - (3) **NO** proof read a 6bd65f9 term. The unprobed path is closed by the pre-pass's "not a region base" refusal, not by
    `self_move`: a gep of the parameter stored into the slot is REFUSED in all 8 modes, and ACCEPTED (reading cell 6, no
    fault) when that one refusal is mutated.
- **NOTES taken:**
  - N1: on adler32_z each probe re-reads a cell its own block loads. So the row adds the STATEMENT READ-530 F1 asked for, not a
    new fault on this object. Kept as the reading of "What this does NOT claim".
  - N2: the term doubles per probe on a path inside a block. **Measured before row 537's proof** (T at 3359825, both terms under
    `--name tl_strlcpy_mc`): TL_strlcpy_mc is 21,558 B against the flag-off term's 14,072 B (1.53×). Under `--name tl_strlcpy`
    the same tool reads 14,060 → 21,546 B (RESULTS-T-STRLCPY Add. 2 reconciles this with READ-535 N3). Block 3 (`*dst++ = *src++`, two probes) carries its tail 4×:
    stores 2 → 5, loads 2 → 8 and sext 1 → 4 over the whole term. The stepper walks one decided path per probe test, so a
    trip still steps one load, one store and two probes. Recorded in row 537's RESULTS.
  - N3 (the probe covers every stored move by induction over the pre-pass refusal, which C4 widens) is evidence's, in READ-535.
  - N4: no row-536 object changed after f66750d.
