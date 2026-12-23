# STATUS-vir row 521, step 2: u32_add on one concrete layout, every target-side premise but the caller's discharged — predictions, pinned BEFORE any proof

Written 2026-12-01 by the 114th vir head on local branch `brownfield-layer`, per PRICE-TARGET-SIDE.md's design and step 1's
measurement (RESULTS-TARGET-B1: at a = 5, ilen 15, base 0x400000 the code is 1,274 bytes, the table has 1 entry, needW is 5).
**When this file is committed, neither the library file nor the mutant exists.** The writer is also the builder.

## The objects (to be written after this file is committed)
- `Brownfield/X86Concrete.lean` (library; `autoImplicit false` from the lakefile):
  - `ilen15 := fun _ => 15` (a padded encoding: every non-branch op is 15 bytes; RESULTS will say so), `base0 := 0x400000`.
  - `layU : S3.Lay3`: ENV [0x10000000, 0x10010000) with env0 = envTop (ρ₀ = []), STACK [0x20000000, 0x20010000 + 8),
    BUF at 0x30000000 with bufN 16, CB at 0x40000000, ret0 0x500000, stubRet base0 + 35 (stubHead at ilen 15 is
    mov 15 + push 15 + call 5), and `live := fun _ => False`.
  - `layU_ok : layU.Ok`, one helper (`Region b n a` with no wrap puts a.toNat in [b, b + n)), and the rest by `omega`.
  - `canonical_of_lt` (a word below 2^47 is canonical) and `asm_at_lt` (every address `asm C pc l` defines is at most
    pc.toNat + bytes C l, when that sum is below 2^64), both general.
  - `u32_add_x86_concrete5`: `u32_add_x86_proved'` at a = 5, with C, P, L, ilen, base the concrete terms above. Its hypotheses
    are exactly `hD`, `hrip` and the source run (`hs`, `hev`); everything else is discharged.
  - Then `u32_add_x86_concrete` for EVERY a in range, the same premises discharged at a free `a`.
- `attempts/TargetB2Mut.lean` (not library), the red, built FIRST: the same layout with two declared defects, bufN 4 (below
  needW 5) and BUF moved inside ENV.

## Predictions
| id | prediction | measured by | falsified if | written |
|---|---|---|---|---|
| TB1 | The mutant build is EXIT=1 with exactly 2 errors, counted in both orders: `hNm` (needW 5 ≤ 4 decided false) and `env_buf` (the omega goal for BUF inside ENV). | the bf log | any other count, or either error at another field | blind |
| TB2 | `layU_ok` closes: all 18 fields (s3/S3/Rel3.lean:38; PRICE-TARGET-SIDE's "17" omits `live_sep`): the 7 bounds by `decide` or `omega`, the 6 region disjointness fields by the Region helper and `omega`, and the 4 `_live` fields and `live_sep` vacuously. | the bf log, EXIT=0 | any field needs more than the helper, omega, `decide` or vacuity | blind |
| TB3 | `canonical_of_lt` and `asm_at_lt` close as general lemmas; hcanon at a = 5 follows from them and `bytes = 1274` by `decide`. | the bf log | either lemma needs a hypothesis beyond those stated | blind |
| TB4 | `u32_add_x86_concrete5` closes keeping exactly hD, hrip, hs and hev; `#print axioms` lists at most propext, Classical.choice and Quot.sound. | the bf log; the kernel's `#check` of the statement | another hypothesis remains, or another axiom | blind |
| TB5 | At a free `a`, `S3.bytes (CU a) (allCode …) = 1274`, `needW main = 5` and the table's needs close by `rfl`, so `u32_add_x86_concrete` holds for every a in range with the same hypotheses as TB4. The size does not depend on a: every op is ilen 15 and branches have fixed lengths. | the bf log | `rfl` fails or does not finish at a free a (then the every-a theorem waits on a size lemma, and RESULTS says so) | blind |
| TB6 | Step 2 takes at most 6 bf builds, the mutant included (the price said 2–6 for hL and hcanon; hb measured at 1). | `saltbuild EXIT=` lines | more than 6 | blind |

## What this does NOT claim
- `hD` (the caller's state) and `hrip` stay hypotheses by design. That `hD` is SATISFIABLE at `layU` is not proved here: its
  layout-only fields (`hi`, `stk`) hold by the choice of layU, `rep` and `words` are vacuous (live is empty, ρ₀ is []), and
  the three memory words (ret0 at rsp0, envLo at cb + 16, stkLo at cb + 24) are at distinct addresses. A witness `Cpu` is a
  separate step.
- ilen 15 is not x86lean's encoder; the byte layout is padded.

**What would show this file wrong:** a row edited after the mutant or the library file is committed.
