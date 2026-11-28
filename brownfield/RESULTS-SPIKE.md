# BROWNFIELD spike — results against the pinned predictions (vir, 2026-11-28; BF1–BF9 scored)

Predictions: seat brief of 2026-11-28 for the spike §6 (BF1–BF9, pinned at seat 22c3446d6a before any proof), then its
Addendum 1 (⊢₂ cannot type a C loop over memory; written before any proof). Object: `object/` = the frozen seat object
(`shasum -a 256 -c object/SHA256SUMS` reads OK). Every Lean run is under `logs/` by `logged-build.sh` (saltbuild, P2). A verdict is
filled only from its instrument's output, never from prose.

| id | verdict | evidence (instrument → output) |
|---|---|---|
| BF1 subset | **HOLDS** | `python3 tools/llvm2s1.py --selftest` → 0 arms failed. Arm A1: the -O0 green file is accepted, promoting exactly `src.addr, n.addr, s, i` and keeping `buf` (16) as memory. Arm A2: each -O1 file is rejected at its `llvm.smin` call. T accepts all three -O0 files (`ACCEPTED …`). The selftest's arms were shown able to fail by three mutants, each KILLED: nsw check removed → A3; reversed translation order → A2; zext made +1 → A4. |
| BF2 lift by equality | **HOLDS, form changed** | `logs/bf-002.log` EXIT=0: `lift_sum (p n) : lowerT (eSum p n) = t_sumcopy p n := rfl`, for EVERY argument, with no edit to compiler/, l1/ or l2/ (`git diff origin/master -- compiler l1 l2` is empty). The stated form, `decide` on a derived `DecidableEq`, is NOT available: `logs/bf-001.log` EXIT=1, "None of the deriving handlers for class `DecidableEq` applied to `Opd` and `Code`" (mutual nested inductive, Lean v4.32.0-rc1). `rfl` for all arguments is a stronger statement than `decide` on one. Axioms: [propext]. |
| BF3 ⊢₂ types it as is | **FALSIFIED** (as Addendum 1 expected, before any proof) | `logs/bf-008.log` EXIT=0: `bf3_untypable (p n Γ Δ τ) : ¬ HasType₂ Γ Δ (eSum p n) τ`, axioms [propext]. The initial state T passes carries `.const (.cap p)`, and ⊢₂ has no rule for a cap constant. Beyond that, `lam`/`fix` forbid caps in their types and `app` needs Δ empty (Typing2.lean:31-66), so no annotation of a loop over memory types. Any lift has the cap atom at the same place, because `lowerA` maps only `Atom.const` to `Opd.const`; that is read from Lower.lean, not proved. |
| BF4 the lift's cost ≤ 4 builds | **HOLDS: 2** | bf-001 (EXIT=1, at LiftDec only; Lift.lean built inside it) and bf-002 (EXIT=0, printing `lift_sum`, `frag_sum`, `s1_sum` axioms). |
| BF5 the green triple | **HOLDS at L2, and SAFETY CARRIED TO S1 by `green_nostick` (bf-010)** | **ROW 473 (11:1x), closing the refuter's HIGH 1 for the green arm:** `logs/bf-010.log` EXIT=0. `s1_nostick` (generic: no L2 fault and evaluable rets ⇒ every stuck S1 state is `done`) and `green_nostick` (T's term for sum_copy, under the contract, in any frame), axioms [propext, Classical.choice, Quot.sound]. Still owed: the L2 refutation of plant_R1's triple. **CORRECTED 11:0x:** `green_s1` carries only the result of a run assumed to finish. No theorem says the S1 run never sticks (`s1_refines`: L2 fault → S1 stuck, not the converse). `logs/bf-005.log` EXIT=0: `green (p n L f) (hL : min n 16 ≤ L) (hf : cells in 0..255) : Triple (RegionAt p L f) (eSum p n) (Post p L f (min n 16))`. The result is `sumTo f p (min n 16)`, and the store is `src`'s region unchanged (`buf` freed). It is proved with L2's own rules (`letOp_rule` + `load_at`/`store_at`/`free_at`/`alloc_axiom` under `op_frame`, `pure_step_rule`, `ret_rule'`) and `loop`, an induction on the remaining trip count at the dispatcher's tag 3. Axioms: [propext, Classical.choice, Quot.sound]. CARRIED TO S1: `logs/bf-007.log` EXIT=0, `green_s1`: every finishing L2 run is matched by an S1 run of `t_sumcopy p n` (T's own term) to `done (sumTo …)`, in the same store, via `s1_refines` + `lift_sum`. **Builds:** 2 to `green` (bf-004 EXIT=1: no big-operator import, `Const.ofL1` missing from 6 simp sets; bf-005 EXIT=0) against a GUESS of 6–15; 4 to the carried statement (bf-006 EXIT=1, a missing `import VIRC.S1`; bf-007 EXIT=0). **Limits:** `Triple` is PARTIAL correctness, so termination is not claimed (the green control shows one run finishing). The contract (`src` length and cell range) is the agent's, unchecked against any caller. |
| BF6 red arm at the plant + witness | **HOLDS: the S1 witness, AND the triple refuted at L2 (`r1_refuted`, bf-011)** | **ROW 473 DUAL (11:3x):** `logs/bf-011.log` EXIT=0. `r1_refuted (Q) : ¬ Triple (RegionAt 0 16 (fun _ => 0)) (eR1 0 16) Q`, under green's own contract (L = n = 16), axioms [propext, Classical.choice, Quot.sound]. The proof combines `alloc_axiom`'s store, `s1_nostick`, and `r1w0` (the S1 run sticks, by `decide`). So "the same contract's proof fails" is now a theorem. The LINE limit stands. **CORRECTED 11:0x:** "fails at the plant" was not measured (no proof attempted on plant_R1), and the line falsifier could not fire. "The witness REFUTES the contract's triple" needs S1 stuck → L2 fault, which is unproved. The sentence is withdrawn. `logs/bf-003.log` EXIT=0, 0 errors. `r1_witness`, by `decide` (kernel evaluation, no native_decide), axioms [propext, Classical.choice, Quot.sound]: n = 16 and a 16-cell `src` at base 0, cells 7 (so the green contract holds). The S1 run of T(plant_R1) is STUCK within the stated bound 500, at a `load` whose operands evaluate to (cap 0, int 16): index 16 of the 16-cell `src` region (`buf` is at base 16). The only load through `src` in T's term is `%5 = load i8, ptr %arrayidx` (T's table: for.body #4), at `plant_R1.c:6:47`. The control `green_same_input`: the green program on the same input finishes at `done 112`. The witness REFUTES the contract's triple for R1, so every proof attempt fails there. **Limit, beside the verdict:** the frozen object's whole loop is on line 6 (26 instructions in T's table), so the LINE test cannot tell the accesses apart. The column is printed and decides nothing. |
| BF7 the -O1 control | **HOLDS (0 stores); its gloss WITHDRAWN** | **CORRECTED 11:0x:** the red arm's fault, the `src[16]` over-read, SURVIVES at -O1 (trip count smin(n,16)+1). Only the `buf` stores vanish, and the green file loses them too. An opcode census of `object/plant_R1.O1.ll` reads 0 `alloca` and 0 `store` (and 1 `call:@llvm.smin.i32`). |
| BF8 price ≤ 5 seat-days | **HOLDS, far under the band** | From seat 22c3446d6a (10:04:08 PST) to bf-003's end (10:25:11): 21.1 min = 43 milli-seat-days (8 h unit), against a 2–5 band. No working interval was posted for brownfield alone, so wall time is the reading. **Limit:** by BF8's own wording, its endpoint (BF6's witness) does not need BF5, the green triple, which the price table puts at 1–2 of the 2–5. So BF8 measures less than the "spike total". That total is reported beside when BF5 lands. |
| BF9 R2 (stretch) | **HOLDS** | `logs/bf-009.log` EXIT=0: `r2_witness` by `decide`, axioms [propext, Classical.choice, Quot.sound]. With plant_R2 (clamp 17 at line 4), n = 17 and a 17-cell `src` of 7s (the green contract holds), the S1 run is STUCK within the stated bound 500, at a `store` whose operands evaluate to (cap 17, int 16): `buf[16]`. T's table puts it at `plant_R2.c:6:44`, the SYMPTOM. The plant (the CAUSE) is `icmp sgt … 17` at `plant_R2.c:4:9`, and the debug table does not link the two. The control `green_r2_input`: done 112 on the same input. So a fix packet built from the failed obligation alone would point at line 6, and the cause must come from elsewhere. |

## T's own disclosures (printed by T on every run)
- `undef_passed`: on the edges out of the entry block, the slots `s` and `i` are passed before any store, as the placeholder 0. That is safe ONLY because T now refuses any read that is not reached by a store on every path. CLOSED by STATUS-vir row 470: a must-define dataflow in T (selftest arm A5 was red first, for the right reason, and the mutant with the check disabled is KILLED). T's Lean output is byte-identical after the change, and the differential still agrees 400/400.
- A `zext` from an i8 cell is the identity, which assumes every i8 cell holds 0..255. The green contract supplies that for `src`.
- T is checked against the native binary: 400 random inputs (seed 20261128, n including ±2³¹ boundaries) through T's term under
  the reference S1 interpreter agree 400/400 with `clang -O0` + `main.c`. Under the zext mutant, 331/400 differ, so the comparison
  can fail.

## The spike in one paragraph (WRITTEN BEFORE the refuter pass; read Addendum 3 of the brief, which corrects it: safety is not carried to S1, T is trusted, and S2/S3 cannot carry T's term)
C → clang -O0 → T → S1 term → lift (rfl) → a semantic triple at L2 → carried to S1. One small C function with a loop and a buffer
went through the whole shape in 8 logged builds (bf-001 … bf-008; bf-009 adds BF9's witness), about 40 minutes of wall time from the pin. The red arm fails
AT the plant with a kernel-checked witness. The two things the brief had wrong, in the same direction:
(1) ⊢₂ plays no part, because it cannot type the loop (BF3 FALSIFIED, Addendum 1).
(2) The price was 2–5 seat-days, and the spike took about 0.1, because the lift is free (`lowerT` is surjective) and L2's logic,
    with one induction, carried the loop.
What the spike does NOT show: any C beyond the first subset (calls, structs, unsigned wrap, uninitialised reads); termination;
the equivalence edge; a contract checked against callers.

## Row 474 (11:2x): T hardened on the brief refuter's probes (local branch)
- **REJECTED now, each by a selftest arm (A6) shown red first:** a load or store whose width differs from the region's element type; a
  GEP whose element type differs from the region's (unscaled indices); an i8 constant outside 0..255; `sext` from i8; a GEP of a GEP
  (which covers `(src + 100)[-100]`).
- **buf's bound is now exercised (A7):** plant_R2 at n = 17 must fault at `buf[16]`. R2's surviving mutants, buf→buf[0] and a 17-cell
  `buf`, are now KILLED.
- **Mutants:** six, one per new check plus R2's two, all KILLED. The three frozen -O0 files are still accepted, and T's Lean output is
  byte-identical.
- **The differential harness is in the tree:** `tools/diff/main.c`, `tools/diff/run_diff.py`. It reads 400/400 agree, and 331/400 differ
  under the zext mutant.
- **NOT closed by this:** T is still TRUSTED for its semantics (no LLVM semantics in Lean), and the checks above are a filter, not a
  proof. Uninitialised ARRAY cells still read L2's zero. Temporal safety (L2 reuses bases) is untouched. S2/S3 still cannot carry T's
  term.

## Row 474, continued (98th head): temporal safety for the FIRST SUBSET, as a kernel-checked predicate on T's term (local branch)
- **The design choice.** Bank 97 offered "no `free` in T, so bases are never reused". It is the wrong remedy. With no free, a C
  use-after-free reads a live region and does not fault, which trades one false green for another. The remedy taken does not change
  T's term (so `green`, `green_nostick` and `r1_refuted` stand untouched). It CHECKS the term instead.
- **`Brownfield/Temporal.lean`, `Tm.ft`:** every `letE` binds a `ret` (so no evaluation frame is ever pushed), and every `free` is
  followed only by further `free`s and then a `ret`. `ft_sum`, `ft_R1` and `ft_R2` hold for every argument, by `rfl`
  (`logs/bf-012.log` EXIT=0, 0 errors, axioms [propext]).
- **The check can fail.** Five hand mutants read `false` (use after free, alloc after free, a jump after free, a frame pushed around a
  free, a use after free under `fix`), and the control reads `true` (bf-012). RED BACKWARDS on the real artifact: a T mutant that
  emits the `free` right after the `alloc` gives a term whose `Tm.ft` is `false` for every argument
  (`attempts/TempMutFreeEarly.lean`, `logs/bf-013.log` EXIT=0, axioms [propext]).
- **T's side, selftest A8:** four temporal-bug shapes, as clang -O0 emits them (`probes/temporal/*.c`, CMD.txt's O0 line), are each
  REJECTED for their own construct. `ret_local` and `store_local_addr` are rejected with "a pointer used as a value". Each carries a
  control: with only the escaping line changed, T no longer rejects for that reason. `malloc_free_use` and `free_realloc` are
  rejected with "holds call". Two T mutants were run, and each failed 2 arms: without the pointer-value check, and without the
  region-base check. Without the region-base check, T still rejects the malloc probes at the call itself. The three frozen -O0 files
  still give byte-identical Lean output (`cmp`).
- **The run-level inference is now a THEOREM** (it was first written here as a paper argument). In `Brownfield/TemporalRun.lean`,
  `after_free` says: if a program satisfies `Tm.ft`, then in any L2 run from any store, every configuration reachable after a `free`
  step is a `ret` or another `free`. So after the first free, no alloc (no base is reused), no load or store, and no jump or branch.
  `sum_after_free` instantiates it for T's sum_copy term, for every argument. The proof shows that `ft` and `chain` are preserved by
  substitution, by atom evaluation and by every O₂ result (a constant). It took two audit runs (bf-014 EXIT=1 with 5 errors at 3
  sites, then bf-015 EXIT=0) and a full library build (`logs/bf-016.log`, then `logs/bf-017.log` after a comment fix, each EXIT=0, 0
  errors). Axioms are [propext, Classical.choice, Quot.sound].
- **LIMIT, stated beside it:** this covers the first subset only (no calls, no malloc/free, no escaping pointer). A subset that frees before further work needs a
  non-reusing allocator or a ghost freed-set, which is a new object.
- **Still open:** uninitialised ARRAY cells read L2's zero (the poison-cell design changes T's term and re-proves `green`). T is still
  trusted for its semantics. S2/S3 still cannot carry T's term.

## Row 474, continued (98th head): uninitialised i8 cells, as T's `--poison` mode (local branch)
- **The design.** With `--poison`, T sets every cell of an i8 array to −1 right after its `alloc` (−1 is outside 0..255, so it is never
  a C value). After every i8 load, T range-checks the loaded value and FAULTS outside 0..255. So a read of a cell no store reached
  faults, where it used to read L2's zero-fill. It is a flag: the default term is byte-identical (`cmp` on all three files), so every
  earlier theorem stands as stated.
- **T's side, selftest A9:** `probes/uninit/read_unwritten.c` (writes buf[0], reads buf[1]) FINISHES with 0 under the default term (the
  stated limit) and FAULTS under poison. Under poison, the green program's results are unchanged (n = 5, 99, 0 and −3), and plant_R1
  still faults. Two mutants each fail one arm: the poison value 0, and the check removed.
- **The differential harness** reads 400/400 agree both plain and with `--poison`. The flag is shown to bind by a mutant that inverts
  the check: plain stays 400/400, and poisoned differs 332/400.
- **`Brownfield/GreenP.lean`:** `greenP` is the green triple for the POISONED term, with the same contract and postcondition.
  `greenP_s1` and `greenP_nostick` carry it to S1, and `ft_sumP` gives the temporal check for every argument. So sum_copy reads no
  uninitialised cell, as a kernel fact (axioms [propext, Classical.choice, Quot.sound]). The proof is `green`'s with three steps added:
  the 16 stores (with buf's contents generalized after each), and a passing check after each of the loop's two loads.
- **Builds:** bf-018 EXIT=1 (`app_fix_rule` is stated for the unpoisoned dispatcher; `app_fix_ruleP` added); bf-019 and bf-020
  EXIT=1 (whnf timeouts at 8M and then 40M heartbeats); bf-021, a probe that prints the goal, showed 16 `Atom.subst` stacked on the
  folded `FatP`; `FatP_subst` (FatP is closed) removed them, and bf-022 EXIT=0; then the library build, bf-023 EXIT=0 with 0 errors. Every log is in `logs/`.
- **The plants under poison (row 479, `Brownfield/RefuteP.lean`):** `r1_witnessP` and `r2_witnessP` show each S1 run sticks at the same
  access as without poison (src[16] for R1, buf[16] for R2). The controls `green_same_inputP` and `green_r2_inputP` finish with 112.
  `r1_refutedP` proves that under green's contract the poisoned plant_R1 has NO triple. The step bound 600 was stated before the runs,
  from the reference interpreter's counts under poison (516, 518, 519, 522). Poison removes no fault from the red arms. Builds:
  `logs/bf-024.log` EXIT=0 (audit), then the library build `logs/bf-025.log` EXIT=0 with 0 errors. Axioms are within the triple.
- **LIMIT:** it covers i8 arrays, the first subset's only arrays, and the frozen object's three files.

## Row 480 (98th head): the differential harness over the plants, under AddressSanitizer (local branch)
- `tools/diff/run_diff.py --file plant_R1|plant_R2 --asan [--poison]` builds the native side with ASan and runs each input in its own
  process. A native ASan report must coincide with a T fault of the SAME access kind (ASan READ = T's load fault, WRITE = its store
  fault), and every other input must agree on the value. A plant without `--asan` is REFUSED (rc 2), since its out-of-bounds access is
  native UB.
- **Readings (seed 20261128, 400 inputs each):** sum_copy 400/400 (0 faults); plant_R1 400/400 (88 faults, each matched); plant_R2
  400/400 (75 faults, each matched). The same holds with `--poison`.
- **The check can fail, and its first form could not.** A T mutant whose interpreter reads 0 on an out-of-bounds load SURVIVED the
  first, coarser matching ("any fault" against any ASan report). It faults one access later, at the store into buf[16]. Matching the
  access kind KILLS it: 88/400 differ for R1, and 75/400 for R2, which is exactly every fault line.
- **LIMIT:** the harness's src is a 16-byte stack array, so both plants first fault at the src[16] read. buf's own bound is
  exercised by selftest A7 (a 17-cell src) and the kernel `r2_witness`, not here.
