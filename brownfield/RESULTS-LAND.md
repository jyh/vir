# STATUS-vir row 518: `land` (C `&&`) through stages A and B — scored (PREDICTIONS-LAND L1–L6)

Scored 2026-12-01 by the 113th vir head on local branch `brownfield-layer`. The predictions (c64fe9a) were committed before any proof
or generated file of the row. L5 was corrected at 5169bb0, also before any such file, and the correction is quoted in its row. The
writer is also the builder. **A non-author read is OWED.**

## The order of acts (git)
1. c64fe9a: PREDICTIONS-LAND. 5169bb0: L5 corrected, because `&&` and `||` differ on two leaves, not one.
2. a919cd3: TL_land_nd.lean (T `--layer --no-default`) and attempts/TypedLandMut.lean. bf-056 `saltbuild EXIT=1`, **red for the
   wrong reason**: 7 errors, all from a bare `emp` (Finding 1).
3. e447683: the red file repaired (`Assn.emp`, `autoImplicit false`), with its declaration unchanged. bf-057 `saltbuild EXIT=1`,
   the declared red.
4. 51d788e: Brownfield/TypedLand.lean. bf-058 `saltbuild EXIT=1`, red at one lemma only: `norm_num` is not in this import chain.
5. 7494c74: `decide` instead. bf-059 `saltbuild EXIT=0`, built in 5.2 s, 0 errors and 0 sorry.

## What is proved (bf-059; each is within the three)
- The agent's lift is an annotation FUNCTION applied to T's term. `tyT τf τr τe` uses `opTy` for each operator's result type, one
  type for code values, and one for `letE`. `eL a b = tyT τL b32T b32T (tl_land_nd a b)`, where the state
  τL = int × (b32 × (b32 × (b32 × (b32 × (bool × int))))).
- `lift_eL` (`rfl`), `eL_typed` (⊢₂ at the empty context), `eL_wf` and `eL_fn` hold for every a and b. `eL_ok2` holds at every
  in-range a and b.
- `eL_triple`: for a and b in the i32 range,
  `Triple Assn.emp (eL a b) (fun v σ => v = .const (.bits .w32 (BitVec.ofNat Width.w32.n (if 0 < a ∧ 0 < b then 1 else 0))) ∧ Assn.emp σ)`.
  That is C's `&&`. The proof case-splits on a's compare and, when a > 0, on b's. The phi slot carries `false` on the
  short-circuit edge and b's compare on the other.
- `land_x86_proved`: `S3.compile_x86_proved` instantiated on `eL`. Its hypothesis list is u32_add_x86_proved's, plus the i32 range
  of a and b. `inRange_i32` derives `hok`'s range from it.
- Also `eU_triple_emp`, row 517's correction (Finding 1).

## Scores
| id | measured | verdict |
|---|---|---|
| L1 | `lift_eL` by `rfl` and `eL_typed`, bf-059. | **HOLDS** |
| L2 | `eL_wf`, `eL_fn` (from `Fragment.ok` by `rfl`), and `eL_ok2` at in-range a and b. | **HOLDS** |
| L3 | `eL_triple`, using only `ofIntW` and `cmp_slt32` (through `cmp0`, a restatement of it at 0 with T's `BitVec.ofNat` form) and the existing rules (`mopR`, `app_fix_rule_gen`, `ite_true/false_rule`, `letE_rule`, `ret_rule'`). No new brick about an operator. | **HOLDS** |
| L4 | `land_x86_proved`, within the three. | **HOLDS** |
| L5 | bf-057 has exactly 2 errors, counted in both orders: TypedLandMut.lean:101 (the a > 0, b ≤ 0 leaf) and :109 (the a ≤ 0 leaf). Everything else elaborated. The run that counts is the SECOND: bf-056 went red for the wrong reason (Finding 1). | **HOLDS** (at bf-057) |
| L6 | 4 bf builds (bf-056 to bf-059), counting the wrong-reason red. | **HOLDS** (4 ≤ 8) |

## Findings
1. **A bare `emp` is not the empty store, and nothing said so until a red went wrong.** The assertion is `VIRL2.Assn.emp`. Under
   autoImplicit, an unknown lowercase name in a signature is bound as a variable. bf-056 failed on it loudly, because it is a body
   position. In row 517's TypedProbe.lean the same name sat only in a signature, so it was silently GENERALISED: `eU_triple` is
   `∀ {emp : Assn}`, as the kernel's `#check` prints. That is stronger than recorded, but it is not the recorded statement.
   RESULTS-TYPED-PROBE Addendum 2 corrects it, and `eU_triple_emp` proves the recorded instance. This row's files set `autoImplicit
   false`.
2. **The shape generalises.** A second function, with two branches, a merge, a phi in the state and a `zext i1`, reached the x86
   machine with the same two changes as u32_add: the 12-line T flag and the agent's annotations. The annotations are now a
   FUNCTION of T's term plus three types, not a hand-written term.
3. **`norm_num` is absent from this chain.** VIRL1/VIRL2 import parts of Mathlib, not NormNum. `decide` closed `2 ^ 63 = …`.

## What this does NOT claim
- The target-side premises, discharged. They are hypotheses, as in rows 517 and the router.
- Anything outside the i32 range. a and b are C `int32_t`s, so that is their whole range.
- The square's bottom edge (clang's own bytes).

## Addendum 1 (2026-12-01, the 114th vir head): evidence's non-author read
evidence read edcbcbc from a git-archive copy (record seat brief of read 518 at e8f3871efa; bus
@118,121,990). Its verdict is **CONCUR**: L1–L6 HOLD. What it checked:
- **Custody.** L5's correction (5169bb0) lands before the first generated file (a919cd3). The truth tables bear it out: the a ≤ 0
  branch never splits on b.
- **L5.** bf-057 has 2 errors in one order and 0 in the other. L4 and L6 were recounted from the logs.
- **The printed statement.** `eL_triple`'s statement, read from the kernel's print, is C's `(a > 0) && (b > 0)` on int32, from
  the real `Assn.emp`.
- **The two theorems differ in exactly two hunks.** `land_x86_proved` and `u32_add_x86_proved` differ only in the head and the
  answer, so `hlive` is carried as row 520 discharges it.
- **F1 (LOW), taken.** The bf-060 audit read 21 theorems, a selection. Its remedy was `autoImplicit = false` in the lib's
  leanOptions, with TypedProbe.lean:77 as the positive control. It is done and scored in RESULTS-AUTOIMPLICIT:
  - bf-063 failed exactly at :77 (twice, once for each `emp`);
  - bf-064 is green over all 42 files with one declared exemption.
  So no name in the library is auto-bound except `eU_triple`'s `emp`.
