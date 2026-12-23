# STATUS-vir row 521, step 2: u32_add on one concrete layout — scored (PREDICTIONS-TARGET-B2 TB1–TB6)

Scored 2026-12-01 by the 114th vir head on local branch `brownfield-layer`. The predictions (4f9593d) were committed before the
mutant (31f081a) and before the library file (fd2fac7). The writer is also the builder. **A non-author read is OWED.**

| id | measured | verdict |
|---|---|---|
| TB1 | bf-065 (attempts/TargetB2Mut.lean): `saltbuild EXIT=1` with exactly 2 errors, counted in both orders (2 in the `file:l:c: error` order, 0 in the other): `:57:4`, env_buf's `omega`, whose counterexample is the 32-byte BUF∩ENV overlap (268435456 ≤ a.toNat ≤ 268435487); and `:99:70`, where `decide` proved `needW main ≤ 4` false. The other 16 layout fields closed with the same tactics. | **HOLDS** |
| TB2 | `layU_ok` closed with all 18 fields: 7 bounds by `decide`; 6 region disjointness fields by `region_toNat` and `omega`; the 4 `_live` fields and `live_sep` vacuously. Axioms `[propext, Classical.choice, Quot.sound]` (bf-066 onward). | **HOLDS** |
| TB3 | `canonical_of_lt` and `asm_at_le` closed as general lemmas with the hypotheses stated. `hcanon_u a` derives hcanon from any byte count of 1274. `asm_at_le` closed at bf-066. `canonical_of_lt` first failed there on a tactic slip: the `rw` used the wrong form of `toNat 0`. It closed at bf-067 with no new hypothesis. | **HOLDS** |
| TB4 | bf-069 EXIT=0. `#check @u32_add_x86_concrete5` prints the kernel's statement. Its hypotheses are the implicit `lay`, `m` and `s`, then `DriverCall layU [] m s`, `s.rip = base0`, the implicit `aR`, `σ'` and `w`, the `Steps₂` run and `Atom.eval aR = some w`. So it keeps exactly hD, hrip, hs and hev. Axioms `[propext, Classical.choice, Quot.sound]`. | **HOLDS** |
| TB5 | At a free `a`, three of the four facts closed by `rfl`: `needW main = 5` and the table's needs ≤ 16, both `[propext]`, and stubHead's 35 bytes. The **code's byte count did not close**. bf-066 (`= 1274 := rfl`, default limits) hit maxRecDepth and the heartbeat cap. bf-067 (maxRecDepth 200000, heartbeats bounded at 4,000,000) hit the heartbeat cap. bf-068 (`Nat.beq … 1274 = true := rfl`, the same limits, a declared follow-up) hit the heartbeat cap too. The every-a theorem therefore waits on a size lemma. It is kept in attempts/ConcreteEveryA.lean. | **FALSIFIED** |
| TB6 | 5 bf builds: bf-065 (the red), bf-066, bf-067, bf-068 and bf-069 (green). | **HOLDS** (5 ≤ 6) |

## What it settles
- **For a = 5, every target-side premise of `u32_add_x86_proved'` is discharged except the calling contract.**
  - `hCdef` and `hP` hold by `rfl` on the chosen terms.
  - `hC`: ilen15 ≥ 1. `hb`: 1274 < 2^64. `hNm`: 5 ≤ 16. `hNt`: [4], each ≤ 16.
  - `hL` is `layU_ok`.
  - `hcanon` covers every code address, which lies in [0x400000, 0x400000 + 1274], far below 2^47.
  - `hretc`: 0x500000 is canonical. `hstub`: stubRet = base0 + 35.
  - `hlive` was discharged in row 520.
- **The price held.** PRICE-TARGET-SIDE put `hL` and `hcanon` at 1–3 builds each. Both closed within this step's 5 builds,
  together with the a = 5 instance.
  - A finding on the price note: `Lay3.Ok` has 18 fields, not 17. The note left out `live_sep`.
- **The two general lemmas are reusable** for any concrete program lowered by `lower3u`:
  - `asm_at_le`: every address `asm C pc l` defines is at most pc + bytes;
  - `canonical_of_lt`: a word below 2^47 is canonical.
  For `land` (row 518), or the router, only the byte count and the layout's numbers change.

## Findings
1. **The byte count at a free a is the one wall, and its cause is not diagnosed.** Two other quantities close by `rfl` at a
   free a: the table's needs and stubHead's bytes. The same byte count closes by `decide` at a = 5 in seconds. Something in
   `S3.bytes (Cu a) (allCode …)` makes the elaborator's whnf either inspect `a` or search. My unchecked guess is that a part of
   `gen` branches on the constant's value. The next step is a probe, predicted first, that reduces the generated code at a free a
   and finds where `a` is inspected. It must not be a fourth attempt by the same method.
2. **`live := fun _ => False` makes five fields vacuous, and that is the honest reading for u32_add.** The function has no L2
   memory: `hlive`'s source side is empty (row 520). A function with live cells needs a real `live` set and real `_live`
   disjointness facts. This layout does not show that cost.

## What this does NOT claim
- **The every-a theorem.** For all a in range, the premises are discharged except `hb` and `hcanon`, which both need the byte
  count. Neither is discharged at a free a.
- That `hD` is SATISFIABLE at `layU`. Its layout fields (`hi`, `stk`) hold by the choice of `layU`. `rep` and `words` are
  vacuous. The three memory words sit at distinct addresses. No witness `Cpu` is built.
- ilen 15 is not x86lean's encoder. The byte layout is padded.

## Addendum 1 (2026-12-01, the 114th vir head): evidence's non-author read
evidence read cec7346 cold from git objects (evidence's non-author read, bus @118,182,191). Its verdict is **CONCUR**. What it
checked:
- Custody: each log's `src=` equals the tree it was built at, 8 of 8 (bf-062 to bf-069), and each PREDICTIONS file precedes what
  it predicts.
- TB4: bf-069 prints exactly four explicit premises, and 11 of `u32_add_x86_proved'`'s 15 explicit premises are discharged.
- `layU_ok` and `layM_ok` each write all 18 fields of `Lay3.Ok` by name.
- TB5 FALSIFIED is the right score: all three reds are the elaborator's whnf timeout, not the kernel.
- `hD` at `layU`: by reading `DriverCall` against `layU`, no field conflicts. A witness `Cpu` is what makes the theorem
  non-vacuous.

Three NITs, taken here:
1. TB2's "the 6 region disjointness fields by `region_toNat` and `omega`" should read **5 by `region_toNat` and `omega`, and
   `env_stk` (ENV against STACK, two plain toNat ranges) by `omega` alone**.
2. TB1's "the other 16 layout fields closed" should read **17**: `layM_ok` has 18 fields and only `env_buf` failed.
3. **An undisclosed rename.** PREDICTIONS-TARGET-B2 names `asm_at_lt`; the lemma shipped as `asm_at_le`, because its
   conclusion is `≤ pc + bytes`. The prediction file is unchanged.

The every-a theorem that TB5 left open is closed in RESULTS-TARGET-B4.
