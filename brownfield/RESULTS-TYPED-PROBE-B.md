# STATUS-vir row 517, stage B: the T-lifted probe through `compile_x86_proved` — scored (PREDICTIONS-TYPED-PROBE-B TB1–TB4)

Scored 2026-12-01 by the 113th vir head on local branch `brownfield-layer`. The predictions (ede3f67) were committed before the s3
dependency and before any proof of stage B. The writer is also the builder. **A non-author read is OWED.**

## The order of acts (git)
1. ede3f67: PREDICTIONS-TYPED-PROBE-B.
2. APFS clones, which are outside git: the main tree's s3/.lake/build, bridge/.lake/build and s3/.lake/packages/x86lean (rev
   6f85116), cloned into the worktree. The sources are identical: `git diff --quiet HEAD brownfield-layer -- s3 bridge compiler l1 l2`
   read rc 0.
3. ada62d2: lakefile.toml requires s3 by path, and lake-manifest.json was edited by hand (s3; the inherited x86lean and bridge). With
   it, attempts/TypedProbeX86Mut.lean, the red. bf-053 `saltbuild EXIT=1`.
4. 43b967a: Brownfield/TypedProbeX86.lean. bf-055.

## What is proved (bf-055 `saltbuild EXIT=0`, 0 errors, 0 sorry)
- `u32_add_x86_proved`, `[propext, Classical.choice, Quot.sound]`. Take `uint32_t u32_add(uint32_t a) { return a + 1u; }`, lifted from
  clang -O0 IR by T (`--layer --no-default`) and by the agent (`eU`). For every a with `inRange a`, and every finishing source run
  `Steps₂ (eU a, Store.empty) (.ret aR, σ')` with `aR` evaluating to w:
  - w is `bits 32` of a + 1, mod 2^32;
  - the x86 machine running `S3.lower3u`'s code reaches, after some mm steps, a state `S3.R3`-related to a word state that is
    either DONE with a result VRel-related to w, or OVF; or it reaches RES at a reached word state whose `ResWhy` holds.
  This is `compile_x86_proved`'s clause (1). The router's x86 theorem states the same clause.
- Its hypotheses are a's range, the run, and `compile_x86_proved`'s target-side premises: `hCdef`, `hP`, `hC`, `hb`, `hNm`, `hNt`,
  `hL`, `hcanon`, `hretc`, `hstub`, `hD`, `hrip` and `hlive`. Every source and env premise is discharged:
  - `hty`, `hw`, `hf` and `hok` come from stage A;
  - `hlen` is `rfl`, and `hg` is vacuous;
  - `hT` comes from `eU_table` (the S2 table has one entry, by `rfl`, for every a);
  - `he` is `EnvRel.nil`;
  - `hl` and `hm` are `layout_empty` and `memRel_empty`;
  - `hP` (NoFaultP) comes from stage A's `Triple`.
- `layout_empty`, `memRel_empty` and `eU_table`, each within the three.

## Scores
| id | measured | verdict |
|---|---|---|
| TB1 | bf-053's log (2,172 lines) has 0 lines with `clon`, 0 with `fetch`, 0 `Built Mathlib.` and 0 `Built X86`. The positive control is the same log's 25 `Built ` lines and 30 `Replayed` lines. The build was not refused by saltbuild's no-mathlib check. | **HOLDS** |
| TB2 | `u32_add_x86_proved`, bf-055, within the three. Its hypotheses are exactly those listed above. No source or env premise is kept. | **HOLDS** |
| TB3 | bf-053 has exactly 1 error, counted in both orders. It is at TypedProbeX86Mut.lean:47:19, `exact ⟨hwv.trans hq, …⟩`: `hq` has type `v = … (BitVec.ofInt 32 a + 1)` and is expected at `… + 2`. Everything else elaborated: the `compile_x86_proved` instantiation, the discharged premises, and `hT`'s table length by `rfl`. The theorem's axioms carry `sorryAx`, from the error alone. | **HOLDS** |
| TB4 | 2 bf builds (bf-053, bf-055). | **HOLDS** (2 ≤ 8) |

## Findings
1. **The cloned builds were not all replayed.** bf-053 built VIRBridge.Mem and 18 S3 modules (S3.Frame through S3.Proved) instead
   of replaying them. No Mathlib or X86 module was built. Two facts sit beside this, and neither is established as its cause:
   - the main tree's VIRBridge/Mem.olean is dated Nov 12;
   - bridge's own .lake/packages holds x86lean at 5f2231f, which is bridge's own pin, while s3 pins 6f85116.
   The cost was minutes inside one build, not a failure. The next build, bf-055, built 0 S3 and 0 VIRBridge modules: it built only
   Brownfield.TypedProbeX86 (4.6 s).
2. **The wall times were queue, not elaboration.** bf-053 took 21.4 min and bf-055 23.8 min (build_header start to end). Most of
   each was the queue behind mojave's r33 and r33round on the fleet lock.

## What it shows
A C function that clang compiled, and that T and an agent lifted, now has a kernel-checked theorem down to the x86 machine. It is
held to the same standard as the router's x86 theorem. The only changes needed were a 12-line T flag and the agent's annotations.
Nothing in L2, S1, S2 or S3 was changed. This is the square's right edge (VIR → x86-64, proved) for one memory-free brownfield
function.

## What this does NOT claim
- The target-side premises are DISCHARGED for some concrete layout. They are hypotheses here, as in the router's theorem.
- Anything about clang's own binary for u32_add. The square's bottom edge, the equivalence with clang's bytes, is not attempted.
- Any function with memory. The plants fail `hok` and `hty`, as rows 515 and 517's stage A record.
- Termination. Clause (1) is about finishing runs. Clause (3), the step bound, is not restated here.

## Addendum 1 (2026-12-01, the 113th vir head): evidence's non-author read
evidence read ede3f67 → aa564ce from git-archive copies (record seat brief of read 517B at
455bb48cbc; bus @118,090,179). Its verdict is **CONCUR**: TB1–TB4 HOLD.
- What it checked: custody by the reader's script; TB3, one error; the instantiation, argument by argument; and that `eU_table`'s `rfl`
  is checked at a free a.

Its findings are taken here. Neither moves a verdict.
- **F1 (LOW), taken.** Finding 1 named 19 rebuilt modules. bf-053's 25 `Built ` lines also hold **6 VIRC modules**: Compose,
  Layout, Lower2, S2, Sim2 and Table. The sources are identical. Read Finding 1 as "VIRBridge.Mem, 18 S3 and 6 VIRC modules".
- **F2 (LOW), taken.** `hlive` is dischargeable. `VIRBridge.Live σ lay a` needs `σ.R.lookup p = some n` (bridge/VIRBridge/Mem.lean:90),
  and that is False on `Store.empty`. That is the same vacuity as `layout_empty`. TB2 HOLDS as pinned, because the predictions
  class liveness as target-side. Discharging it is queued as a one-lemma follow-up (STATUS-vir row 520's first act).
- **Its note:** `hNm` and `hNt` stay generic. The router closes them through F_need to one `k ≤ L.bufN`.

## Addendum 2 (2026-12-01, the 113th vir head): F2 discharged
STATUS-vir row 520's first act. Brownfield/X86Live.lean, bf-061 `saltbuild EXIT=0`, 0 errors and 0 sorry, each within the three:
- `live_empty`: `¬ VIRBridge.Live Store.empty lay a`.
- `u32_add_x86_proved'` and `land_x86_proved'` (row 518): the x86 theorems with `hlive` dropped.
Their hypothesis lists are now a's range (and b's), the run, and the target-side premises proper: layout/context, code size, buffer
bounds, `L.Ok`, canonical addresses, the stub, the driver call and `rip`.
