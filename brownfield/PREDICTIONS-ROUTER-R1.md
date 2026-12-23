# STATUS-vir row 528, piece R1: the router's concrete LAYOUT — predictions, pinned BEFORE any proof

Written 2026-12-01 by the 115th vir head on local branch `brownfield-layer`, from PRICE-ROUTER-CONCRETE (063fce7). The Lean lives
in k7 (a new file on a local branch of the main tree). Its first build is a k7 PIN build, HELD by the helm's 02:25 BRAKE; these
predictions are pinned now and scored at that build. **When this file is committed, neither file below exists.** The writer is
also the builder.

## The objects
- `k7/attempts/RouterR1Mut.lean`, the RED, built first: `live_lt` WITHOUT the window premise `p + 87 ≤ 0x2000000`.
- `k7/K7/RouterConcrete.lean` (library, part R1):
  - `layR σ`: layU's ten placement fields with `env0 := 0x1000FFF0` (envTop − 16, for ρ₀'s two words) and
    `live := VIRBridge.Live σ scaleLay`;
  - `live_lt`: under `σ.R = Finmap.singleton p 87`, `0 ≤ p` and `p + 87 ≤ 0x2000000`, every byte of a live cell is below
    0x10000000 (envLo);
  - `layR_ok : (layR σ).Ok`, under those three premises plus `σ.WF`, `Placed σ` and `CellsInR σ` (for `loader_ok`);
  - `hlive_r : ∀ a, VIRBridge.Live σ scaleLay a → (layR σ).live a`.

## Predictions
| id | prediction | measured by | falsified if | written |
|---|---|---|---|---|
| RR1 | The 13 clauses of `Lay3.Ok` that do not read `live` close as `layU_ok`'s did, each after `simp only [layR]` (σ must leave the goal, or `decide` refuses it): 7 by `decide` (env0's two included) and 6 by omega (5 of them over `region_toNat`). | the bf log | a clause needing another method | blind |
| RR2 | The 4 `_live` clauses close by `live_lt` and omega, and `live_sep` is `VIRBridge.sep_of_layout (K5.loader_ok hw hpl hc).1` with no new proof. | the bf log | a `_live` clause needing more than `live_lt`, or a new separation proof | blind |
| RR3 | `hlive_r` is the identity (`fun _ h => h`). | the bf log | any other proof | blind |
| RR4 | The red has exactly 1 error, at `live_lt`'s final omega. | the mutant's log | 0 errors, or more than 1 | blind |
| RR5 | Axioms are at most propext, Classical.choice and Quot.sound. 3 builds after the pin build: the red, then the library at most twice. | `#print axioms`; `saltbuild EXIT=` lines | another axiom, or more than 3 builds | blind |

**What would show this file wrong:** a row edited after either file is committed.
