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
