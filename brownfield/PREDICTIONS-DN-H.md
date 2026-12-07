# PREDICTIONS-DN-H — STATUS-vir row 842 (PRICE-MUSL-DN-0B stage H): musl v1.1.1's __dn_expand DIVERGES at census case T2

Written 2026-12-06 by the 207th vir head on local branch `brownfield-layer`. **Every statement of a result names B1's ASSUMED
contract: under `--one-region base:end,src` the parameters `end` and `src` point INTO base's region and enter as Int offsets;
the caller guarantees 0 ≤ each offset ≤ base's length; T checks none of it. The witness meets it.** Both terms are musl's text
under D1; they are RESULTS-DN-0A's objects (DnExpandJProbe's `e_v1`, `e_v2`).

## 0. The statements (written BEFORE any build of this row; §1 measures, §2 predicts)
**Why a divergence theorem and not a refutation** (PRICE-MUSL-DN-0B §1, FINDING): `Triple` is fault-freedom plus PARTIAL
correctness, so a run that never stops satisfies every triple whose precondition its store meets. The claim at T2 is therefore
stated outside Triple, as: **from the two regions holding T2's message `C0 00` (a compression pointer to itself), every
configuration v1.1.1's ⟶₂ run reaches has a step**: it never returns (`ret` has no step) and never faults (a fault is a
non-terminal configuration with no step).

**The route.** No ⟶₂ cycle is computed. The IR run of the lowered term is computed (it is a step FUNCTION, `stepIR`), shown
periodic by the kernel, and carried back to ⟶₂ by the compiler's S1 theorem in the direction its converse proof already uses:
a ⟶₂ run that STOPS forces the IR run to stop. Contrapositive: an IR run that never stops means a ⟶₂ run that never stops.

```lean
-- Brownfield/Diverge.lean (namespace Brownfield.DIV): generic, no musl in it.

/-- runIR composes (a run that stopped stays stopped). -/
theorem runIR_add (a b : Nat) (s : St × Store) : runIR (a + b) s = runIR b (runIR a s)

/-- THE CYCLE LEMMA. An IR run that reaches a state c from which c recurs after p + 1 steps never stops: no state it reaches
  lacks a step (neither `done` nor S1's fault). From IRN.det_stuck: a stopped run bounds every run from its start. -/
theorem irn_cycle_never_stops {s₀ c : St × Store} {k p : Nat} (hk : IRN k s₀ c) (hc : IRN (p + 1) c c) :
    ∀ n t, IRN n s₀ t → stepIR t ≠ none

/-- The same, from two kernel facts about the step-bounded run `runIR`: it has a step at K, and it is back at K after p + 1. -/
theorem never_stops_of_runIR_cycle (s₀ : St × Store) (K p : Nat)
    (hs : (stepIR (runIR K s₀)).isSome = true) (heq : runIR (K + (p + 1)) s₀ = runIR K s₀) :
    ∀ n t, IRN n s₀ t → stepIR t ≠ none

/-- THE LINK. For a program the compiler accepts, an IR run of `lowerT e` that never stops means a ⟶₂ run of e that never
  stops. A reached `ret a` with `Atom.eval a = some w` gives an IR `done` (s1_refines part 1); with `none`, an IR stuck `run`
  state (sim_n + match_ret_none, s1_converse's own route); a reached fault, an IR stuck `run` state (s1_refines part 2). -/
theorem src_never_stops (e : Tm₂) (hok : Fragment.ok e = true) (σ : Store)
    (hI : ∀ n t, IRN n (.run (lowerT e) [] [], σ) t → stepIR t ≠ none) :
    ∀ S, Steps₂ (e, σ) S → ∃ S', Step₂ S S'

-- Brownfield/DivergeDnExpand.lean (namespace Brownfield.DNH): the closed instance at D3 = census case T2.

theorem preD3 : P2 msgD3 destD3 bBD3 bDD3 (wst2 msgD3 destD3 bBD3 bDD3) ∧ Store.WF (wst2 msgD3 destD3 bBD3 bDD3)
theorem frag_v1D3 : Fragment.ok (eD (e_v1 endD3 srcD3 spaceD3) bBD3 bDD3) = true
theorem cyc_step : (stepIR (runIR K₃ s₃)).isSome = true                 -- s₃ the lowered term's start at wst2 D3
theorem cyc_eq : runIR (K₃ + (p₃ + 1)) s₃ = runIR K₃ s₃                  -- decide +kernel; K₃, p₃ measured (§1)

/-- HEADLINE: musl v1.1.1's __dn_expand never stops from T2's two regions (a pointer to itself): every configuration its ⟶₂
  run reaches has a step, so it neither returns nor faults. The store meets the precondition and is well formed.
  ASSUMED (B1). -/
theorem v1_diverges_D3 :
    P2 msgD3 destD3 bBD3 bDD3 (wst2 msgD3 destD3 bBD3 bDD3) ∧ Store.WF (wst2 msgD3 destD3 bBD3 bDD3) ∧
    ∀ S, Steps₂ (eD (e_v1 endD3 srcD3 spaceD3) bBD3 bDD3, wst2 msgD3 destD3 bBD3 bDD3) S → ∃ S', Step₂ S S'

/-- Corollary: no ⟶₂ run from that store reaches a `ret`. -/
theorem v1_never_returns_D3 (a : Atom₂) (σ' : Store) :
    ¬ Steps₂ (eD (e_v1 endD3 srcD3 spaceD3) bBD3 bDD3, wst2 msgD3 destD3 bBD3 bDD3) (.ret a, σ')

/-- Control: v1.1.2, the fix, RETURNS -1 from the same store (T: done at step 318, -1; native RET -1). -/
theorem v2D3_r : retOf (runIR 4000 (.run (lowerT (eD (e_v2 endD3 srcD3 spaceD3) bBD3 bDD3)) [] [],
    wst2 msgD3 destD3 bBD3 bDD3)) = some (-1)
```

**The one new instrument: equality of IR states, decided by the kernel.** `cyc_eq` needs `DecidableEq (St × Store)`. The IR's
`Opd`/`Code` (mutual, nested through `List`), `Val` and `St`, and L2's `Store`, carry none; Brownfield/IRDecEq.lean derives them
(`deriving instance`, no compiler file edited; `Store`'s two fields are Finmaps, whose instance is mathlib's). UNMEASURED: that
the derived instances REDUCE in the kernel (a well-founded instance would not: a seat card). §1's probe measures it before
anything is pinned; if it fails, the instrument is a structural Bool equality with a soundness lemma, priced then.

**What the statements do not say.** They say nothing about v1.1.1 on any other store, and nothing about the x86 code: S1 only.
The cycle is the IR's, not T's interpreter's (dn_cycle.py measured T's: 6 apps from step 106); PRICE-MUSL-DN-0B's "what would
show this wrong" names Lean's run not repeating where T's does, and §1 measures exactly that.

## 1. Measured by the probe (after §0's commit fc77a426; no claim rests on a probe)
- **bf-944, `attempts/DnCycleProbe.lean`: saltbuild EXIT=1, the imports did not build.** IRDecEq's `deriving instance
  DecidableEq for Opd, Code` was refused ("None of the deriving handlers for class `DecidableEq` applied to `Opd` and `Code`"):
  the toolchain's handler (Lean/Elab/Deriving/DecEq.lean, v4.32.0-rc1) returns false for a NESTED inductive ("nested inductive
  types are not supported yet"), and `Opd` holds `List Opd`. `Store`'s line derived; `Val`'s and `St`'s failed for want of
  `Code`'s. So §0's "derived" instrument became §0's named fallback: **a Bool equality by STRUCTURAL recursion** (`opdB`,
  `opdsB`, `codeB`, each `termination_by structural`), its soundness and reflexivity (mutual structural theorems), and the
  instances `decidable_of_iff` from them; `Val`, `St` and `Store` then derive theirs. A false positive is impossible by
  construction (the instance's `true` branch carries the soundness proof).
- **bf-945, the same probe on that instrument: saltbuild EXIT=0 (4.9 s wall), 0 errors.** (Q1) The kernel reduces the instances:
  a nested `Code` term equal to itself and unequal to a one-literal change, an `St` with a code value in its environment, the
  D3 store equal to itself and unequal to D1's, and the WHOLE IR state after 300 steps compared with itself, each by
  `decide +kernel`. `Fragment.ok` is true for both terms at D3. (Q2) Floyd's method on Lean's IR run of v1.1.1 at D3 (#eval):
  **the run enters its cycle at step μ = 107 and the period is λ = 124 steps**; it has a step at 107, `runIR (107 + 124)` equals
  `runIR 107`, and every state of the period has a step. v1.1.1's run does not stop within 20,000 steps; **v1.1.2's stops at
  step 319, returning -1**.
- **Against T** (dn_cycle.py, row 839; mk_dn_wit.py --h): T's cycle starts at its step 106 with a period of 124 steps (4 of the
  13 hangs; 127 in the other 9, other stores), and T's v1.1.2 finishes at step 318. Lean's IR is one step later at both ends
  (107, 319) with the same period, so T's interpreter and the lowered term's IR run step for step here, offset by one. That is
  an observation at one store, not a claim.

## 2. Predictions (pinned BEFORE bf-946 and bf-947)
The objects at the pin: `Brownfield/IRDecEq.lean` (6,464 B, sha256/12 be5fc6d35bbe), `Brownfield/Diverge.lean` (4,772 B,
335d8accd02e), `Brownfield/DivergeDnExpand.lean` (6,510 B, 008b9a312fa3), `attempts/DivergeDnExpandRed.lean` (1,526 B,
42fca8f437d4), `Brownfield/DnExpandWitH.lean` (1,091 B, f5f1270d960e). `tools/open_census.py` over the five Lean files of this
row (the probe included): 0 findings. Namespaces `Brownfield.IREq`, `Brownfield.DIV`, `Brownfield.DNH`, `Brownfield.DNHR` and
`Brownfield.DNHP` are new.

| id | prediction |
|---|---|
| DNH0 | `Brownfield/DnExpandWitH.lean` equals a fresh `mk_dn_wit.py --h` regeneration and the default mode regenerates `Brownfield/DnExpandWit.lean` (`cmp` 0 each), at the pin and at scoring; the tool prints both TL files IDENTICAL. |
| DNH1 | bf-946, `PRIO=P1 ./logged-build.sh bf-946 Brownfield.DivergeDnExpand`: `saltbuild EXIT=0`; 0 errors in both orders; 0 `sorry`. Exactly 13 `#print axioms` lines of DivergeDnExpand's own, each listing a subset of {propext, Classical.choice, Quot.sound}: no `sorryAx`, no `Lean.ofReduceBool`. |
| DNH2 | THE CYCLE: `cyc_step` (a step at 107) and `cyc_eq` (`runIR (107 + (123 + 1)) s3 = runIR 107 s3`, the whole state) hold by the kernel; the instrument's NO controls hold: `cyc_not_at_106` and `cyc_not_period_123` (each `decide (…) = false`, a TRUE fact). |
| DNH3 | THE HEADLINE: `v1_diverges_D3` (the precondition, WF, and every reached configuration has a step) and `v1_never_returns_D3` are green, by the generic `never_stops_of_runIR_cycle` and `src_never_stops` (no musl in Brownfield/Diverge.lean). |
| DNH4 | THE CONTROL: `v2D3_r` = `some (-1)` and `v2_returns_D3` (v1.1.2's ⟶₂ run from the same store reaches a `ret`, by S1's converse) are green. |
| DNH5 | bf-947, `PRIO=P1 ./logged-build.sh bf-947 attempts/DivergeDnExpandRed.lean` (after bf-946 green): `saltbuild EXIT=1`; exactly 5 errors in both orders: 4 ``Tactic `decide` proved that the proposition … is false`` at 15:17 (DHR1), 19:23 (DHR2), 23:27 (DHR3), 27:15 (DHR4), and 1 `omega could not prove the goal` at 35:2 (DHR5); no other error; no abort (no `Stack overflow`, EXIT not 134). Positions derived from the file's text (awk) before the build. |
| DNH6 | 4 logs (bf-944..947), against the row's bound of 5. `git diff --name-only --diff-filter=MDR <this pin>..HEAD` lists 0 files at scoring. |

## What would show this wrong
- `cyc_eq` FALSE in the kernel where the compiled #eval said true: the instance's compiled code and its kernel reduction
  disagreeing (a finding about the instrument, not about musl). A FALSE heavy decide can abort the build (a seat
  card); declared here.
- The kernel's comparison of two DIFFERENT heavy states (DH3's controls) recursing past the stack: the probe compared a state
  only with itself. Declared: DH3 would then abort bf-946 (EXIT=134), and the controls move to a smaller projection.
- `preD3`'s elaborator `decide`s over dest's 10 cells (D1 had 4) timing out.
