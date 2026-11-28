# BROWNFIELD spike — results against the pinned predictions (vir, 2026-11-28; BF1–BF8 scored, BF9 not reached)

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
| BF5 the green triple | **HOLDS** | `logs/bf-005.log` EXIT=0: `green (p n L f) (hL : min n 16 ≤ L) (hf : cells in 0..255) : Triple (RegionAt p L f) (eSum p n) (Post p L f (min n 16))`. The result is `sumTo f p (min n 16)`, and the store is `src`'s region unchanged (`buf` freed). It is proved with L2's own rules (`letOp_rule` + `load_at`/`store_at`/`free_at`/`alloc_axiom` under `op_frame`, `pure_step_rule`, `ret_rule'`) and `loop`, an induction on the remaining trip count at the dispatcher's tag 3. Axioms: [propext, Classical.choice, Quot.sound]. CARRIED TO S1: `logs/bf-007.log` EXIT=0, `green_s1`: every finishing L2 run is matched by an S1 run of `t_sumcopy p n` (T's own term) to `done (sumTo …)`, in the same store, via `s1_refines` + `lift_sum`. **Builds:** 2 to `green` (bf-004 EXIT=1: no big-operator import, `Const.ofL1` missing from 6 simp sets; bf-005 EXIT=0) against a GUESS of 6–15; 4 to the carried statement (bf-006 EXIT=1, a missing `import VIRC.S1`; bf-007 EXIT=0). **Limits:** `Triple` is PARTIAL correctness, so termination is not claimed (the green control shows one run finishing). The contract (`src` length and cell range) is the agent's, unchecked against any caller. |
| BF6 red arm at the plant + witness | **HOLDS** | `logs/bf-003.log` EXIT=0, 0 errors. `r1_witness`, by `decide` (kernel evaluation, no native_decide), axioms [propext, Classical.choice, Quot.sound]: n = 16 and a 16-cell `src` at base 0, cells 7 (so the green contract holds). The S1 run of T(plant_R1) is STUCK within the stated bound 500, at a `load` whose operands evaluate to (cap 0, int 16): index 16 of the 16-cell `src` region (`buf` is at base 16). The only load through `src` in T's term is `%5 = load i8, ptr %arrayidx` (T's table: for.body #4), at `plant_R1.c:6:47`. The control `green_same_input`: the green program on the same input finishes at `done 112`. The witness REFUTES the contract's triple for R1, so every proof attempt fails there. **Limit, beside the verdict:** the frozen object's whole loop is on line 6 (26 instructions in T's table), so the LINE test cannot tell the accesses apart. The column is printed and decides nothing. |
| BF7 the -O1 control | **HOLDS** | An opcode census of `object/plant_R1.O1.ll` reads 0 `alloca` and 0 `store` (and 1 `call:@llvm.smin.i32`). |
| BF8 price ≤ 5 seat-days | **HOLDS, far under the band** | From seat 22c3446d6a (10:04:08 PST) to bf-003's end (10:25:11): 21.1 min = 43 milli-seat-days (8 h unit), against a 2–5 band. No working interval was posted for brownfield alone, so wall time is the reading. **Limit:** by BF8's own wording, its endpoint (BF6's witness) does not need BF5, the green triple, which the price table puts at 1–2 of the 2–5. So BF8 measures less than the "spike total". That total is reported beside when BF5 lands. |
| BF9 R2 (stretch) | not reached | |

## T's own disclosures (printed by T on every run)
- `undef_passed`: on the edges entry→if.then and entry→if.end, the slots `s` and `i` are passed before any store, as the placeholder 0.
  Both are stored in `if.end` before any load. An undefined read would be a C bug that this placeholder MASKS. T should refuse it, and
  does not yet: this is a known gap in T, and it is listed.
- A `zext` from an i8 cell is the identity, which assumes every i8 cell holds 0..255. The green contract supplies that for `src`.
- T is checked against the native binary: 400 random inputs (seed 20261128, n including ±2³¹ boundaries) through T's term under
  the reference S1 interpreter agree 400/400 with `clang -O0` + `main.c`. Under the zext mutant, 331/400 differ, so the comparison
  can fail.

## The spike in one paragraph (for the brief's next addendum)
C → clang -O0 → T → S1 term → lift (rfl) → a semantic triple at L2 → carried to S1. One small C function with a loop and a buffer
went through the whole shape in 8 logged builds (bf-001 … bf-008), about 40 minutes of wall time from the pin. The red arm fails
AT the plant with a kernel-checked witness. The two things the brief had wrong, in the same direction:
(1) ⊢₂ plays no part, because it cannot type the loop (BF3 FALSIFIED, Addendum 1).
(2) The price was 2–5 seat-days, and the spike took about 0.1, because the lift is free (`lowerT` is surjective) and L2's logic,
    with one induction, carried the loop.
What the spike does NOT show: any C beyond the first subset (calls, structs, unsigned wrap, uninitialised reads); termination;
the equivalence edge; a contract checked against callers.
