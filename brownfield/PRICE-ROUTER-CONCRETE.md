# STATUS-vir row 528: the router on a concrete layout and witness — the price, before any proof

Written 2026-12-01 by the 115th vir head on local branch `brownfield-layer`, from reading the sources only (no build). The
subject is `K7.router_triple_x86_proved_p` (k7/K7/RouterProved.lean), the first program WITH MEMORY. Rows 521–527 discharged
the target-side premises for u32_add and land, whose stores are empty (`live := fun _ => False`). This note asks what changes
when the store holds the router's 87-cell region, and it prices the work. The writer is also the builder.

## What the router's theorem keeps (read at RouterProved.lean:16–37)
- **Source side** (stays, as for every program): `RegionAt p 87 f σ`, the S/T bounds, `σ.WF`, `Placed σ`, `CellsInR σ`, the run
  `hs` and `hev`.
- **Code side**: `hCdef`, `hP`, `hC`, `hb`, `hN : 5 ≤ L.bufN`, `hcanon`, `hretc`, `hstub`. F is CLOSED and its table is nil
  (`F_tbl_nil`), so every size fact is a closed `decide`, as land11's were (RESULTS-TARGET-LAND11). `hcanon` comes from row
  527's generic `hcanon_base0`.
- **Machine side**: `hL : L.Ok`, `hD : DriverCall L (capWords scaleLay p 87) (scaleMem σ) s`, `hrip`, and
  `hlive : ∀ a, Live σ scaleLay a → L.live a`.

## Finding 1: `layU` does NOT extend unchanged. Two fields move.
- **env0.** ρ₀ is `capWords scaleLay p 87 = [scaleLay p, 87]`, two words. `DriverCall.hi` asks
  `env0 + 8·|ρ₀| ≤ envTop`, and `layU.env0 = envTop` (it was built for ρ₀ = []). So env0 := envTop − 16.
- **live.** `layU.live` is empty, so `hlive` fails for any store with a cell. The default makes live the bridge's own set:
  `live := VIRBridge.Live σ scaleLay`. Then:
  - `hlive` is the identity;
  - `live_sep` is `VIRBridge.sep_of_layout` applied to `K5.loader_ok`'s layout, a generic lemma (no new proof);
  - the layout depends on σ. That is allowed: the theorem is per σ, and only the live set reads it.
- The other nine fields are layU's. Lay3.Ok's 13 non-live clauses carry over by definitional equality, except env0's two
  (`env0_le_top`, `envlo_le_env0`), which are new `decide`s.

## Finding 2: the region needs a placement window, which becomes a NEW explicit hypothesis
The scaled loader puts cell i of the region at byte 8·(p + i). The four `_live` clauses (ENV, STACK, BUF and CB against live)
need those 696 bytes to avoid [0x10000000, 0x40000020). `Placed` gives only 0 ≤ p and p + 87 ≤ 2^60. The default adds
`p + 87 ≤ 0x2000000` (so the region's last byte is below envLo = 0x10000000) as a premise of the concrete theorem. It
restricts WHERE the caller's region sits, never its contents, and the statement says so.
- It INCLUDES p = 0, the placement every existing k7 router result uses (RouterR4, RouterExits, and RouterDriver's `RInv`: one
  87-cell region at 0). So the concrete theorem can be read beside them.
- Amended before any predictions (the first cut chose a window above CB, `0x0A000000 ≤ p`, which excludes p = 0).
- The alternative (driver regions above 2^63, where no placed cell can reach) needs no hypothesis but puts the stack in the
  non-user half of the address space. Rejected: a concrete layout should look like a user process.

## Finding 3: the witness is the risk, because x86lean's `Mem` is an association list
`DriverCall.rep : Rep (scaleMem σ) s.mem L.live` asks every live cell to read back its word. With p and f free, the witness
memory holds 87 symbolic word writes, and no `decide` sees through it. The default construction:
- the cells first: 87 writes of `ofInt (f (p + i))` at `scaleLay p + 8i`, on `Mem.empty`;
- then the driver's five words on top: ret0 at rsp0, envLo and stkLo at cb + 16 and cb + 24, scaleLay p and 87 at env0 and
  env0 + 8.
- `ret`, `cb16`, `cb24` and `words` then read the TOP writes. Each is a read at a written address, with a frame over the
  other top writes, which sit at concrete, distinct addresses.
- `rep` is an induction over the cell writes with `VIRBridge.Rep.store` (which exists), then a frame through the top writes
  (they sit at 0x10000000 or above, the cells below it). Finally `scaleMem σ (8(p + i)) = ofInt (f (p + i))` from `RegionAt`.
- `stopped`, the four registers, `hi` and `stk` are `rfl` or `decide`, as for cpuU.

## Finding 4: the home is k7 on a branch of the MAIN tree, not brownfield
- k7 pins compiler, l3, k5 and s3 at 859bce8 by git (ERRATA-MODINT E1), and brownfield takes compiler and s3 by path. Requiring
  k7 from brownfield would put two sources of `compiler` in one workspace, which Lake rejects.
- ~~k7 is built in the main tree, so one new file there is an incremental build.~~ **CORRECTED the same hour, by measurement:**
  the main tree's k7/.lake/packages holds NO clone of its four pinned deps (compiler, l3, k5, s3 at 859bce8), and no vir
  worktree does (`git worktree list`, five trees). ml-pin-k7's log shows them CLONED at that build (3,144 jobs). So any k7
  build now is a PIN build: four clones and about 3,144 jobs. The helm's BRAKE of 02:25 (@118,225,163) holds exactly that.
  **R1–R3 are HELD until Data reads ≥ 25 GiB or his word.** Writing the Lean is not held; building it is.
- The file `k7/K7/RouterConcrete.lean` imports `K7.RouterProved` and restates the four generic lemmas it needs from
  brownfield (`region_toNat`, `canonical_of_lt`, `asm_at_le`, `hcanon_base0`; about 40 lines, no program named). Nothing on
  the frozen object is edited. The branch stays local until row 523's push question is ruled.

## The price
| piece | what | lines | builds |
|---|---|---|---|
| R1 | `layR σ` and `layR_ok` (2 env0 clauses by `decide`, 4 `_live` clauses by omega over the window, live_sep generic) | ~50 | 2 |
| R2 | the witness `cpuR p f` and `driverCall_r`: a fold lemma for `rep`, frame reads for the five words | ~100 | 3–5 |
| R3 | closed size facts (bytes, need, stub) by `decide`; `hcanon` by `hcanon_base0`; `router_x86_run` at cpuR | ~40 | 1–2 |
| red | one mutant before R2's library build (a driver word at the wrong address, as row 521's W1) | — | 1 |
| | **total** | **~200** | **7–10, at P2, plus ONE k7 pin build first (held by the BRAKE)** |

**The one unmeasured line is R2's elaborator cost:** reading a concrete address through five concrete writes over 87 symbolic
ones. A probe of ONE read (ret0 at rsp0) and ONE cell read comes first, before R2's predictions are pinned.

## Default (taken unless a word comes): the order above, after row 527 lands
Row 527 first (it is running, and `hcanon_base0` is its product). Then R1, the probe, and R2–R3, each with its predictions
pinned before any proof and its red first.
**What would show this note wrong:** a DriverCall field this note did not list, or a `Lay3.Ok` clause that reads `live` and is
not among the five named here.
