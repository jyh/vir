# OBJECT-MODINT — fixed-width modular integers as a VIR layer (O95; the Lean arm first)

**Frozen** at the commit that adds this file, BEFORE any layer file is written. Nothing here is edited after that. An erratum is a
separate file beside it. **Ruled** (his words at the 11-30 sitting, ASK 6): *"yes"*. The Lean arm builds the layer now. The
MetaPRL arm is priced (about 17–33 seat-days) and HELD until the Lean arm lands. Bit-vector facts that need search are proved by
hand, with no `bv_decide`. C's signed overflow is a FAULT at the operation. "No `int` arithmetic ⇒ no overflow check" is one
compiler theorem. **Source:** vir's price of 11-29 (in the seat record, not in this repository), with its three measured
addenda. Each choice below is marked RULED (his) or DEFAULT (vir's, reversible by his word, and recorded as an erratum if
reversed). His framing is kept: the VIR keeps unbounded `int` for specifications, and modular types are for where C means wrap.

## §0 Scope
- **IN.** Layer L2's signature Σ₂ and the compiler's stages S1, S2 and S3 are EXTENDED IN PLACE (DEFAULT), on a branch, so the VIR
  stays one language with one compiler. Every count already scored stays readable at the sha that wrote it. The harness re-pins any
  reader of the working tree before the first layer file lands (red first).
- **OUT.** L3–L5. The MetaPRL arm (held). The brownfield translator's emission of these operators, and the three-way classification
  of each lifted operation (proved-no-wrap · declared-intentional · unresolved): both are O111's.

## §1 Types and constants (DEFAULT)
- B_M = B₂ ∪ { `bits w` | w ∈ {8, 16, 32, 64} }. The types are sign-agnostic, as in LLVM IR and Lean's `BitVec`; signedness is a
  property of the OPERATION.
- A constant `bits w k` has k : `BitVec w`.

## §2 Pure operators (total, so they enter P; `Sig.Lawful`'s `pTotal` must still hold)
- `add w`, `sub w`, `mul w` and `neg w`, modulo 2^w.
- `eq w`; `slt w`, `sle w`, `ult w` and `ule w`, each answering `bool`.
- `and w`, `or w`, `xor w` and `not w`.
- `zext w w′` and `sext w w′` for w < w′; `trunc w w′` for w > w′.
- The bridges to specifications:
  - `ofInt w : int → bits w`, modulo 2^w.
  - `toInt_s w : bits w → int`, the two's-complement reading. It fits a 64-bit word at every w.
  - `toInt_u w : bits w → int`, **for w ≤ 32 only** (DEFAULT). At w = 64 its result can be ≥ 2^63. That does not fit the
    compiler's `int` word, so it would reintroduce an OVERFLOW path, and it is not in P_M.

## §3 Faulting operators (in O, beside L2's region operations)
`Sig.Lawful` requires every pure operator to be total (l1/VIRL1/Safety.lean). So these go in O. Each one either answers, with the
store unchanged, or FAULTS: `opStep` is `none`, and the configuration is L2's FAULT (no step, not terminal), the same ending as an
index fault.
- **Shifts:** `shl w`, `lshr w` and `ashr w` fault when the amount (a `bits w`, read unsigned) is ≥ w.
  - C calls this UB, LLVM gives poison, and x86 masks the count. A total masked reading would agree with the machine and disagree
    with C, so it is REJECTED.
- **Division** (DEFAULT, IN as faulting operators):
  - `udiv w` and `urem w` fault on a zero divisor.
  - `sdiv w` and `srem w` fault on a zero divisor and on INT_MIN_w / −1. They truncate toward zero, as C and x86 `idiv` do.
  - Lean's total convention (x / 0 = 0) is REJECTED: it would claim a value where the machine takes `#DE`.
- **Checked arithmetic** (**RULED**: C's signed overflow is a FAULT at the operation, never the OVERFLOW exit and never a wrap):
  - `add_nsw w`, `sub_nsw w` and `mul_nsw w` fault when the exact signed result leaves [−2^(w−1), 2^(w−1)).
  - `add_nuw w`, `sub_nuw w` and `mul_nuw w` fault when the exact unsigned result leaves [0, 2^w).
- **The memory boundary** (DEFAULT): L2's `load` and `store` are unchanged (an `int` index, `int` cells). A program reaches memory
  through `toInt_s` and `toInt_u` (w ≤ 32) and comes back through `ofInt`. No new region operation is added.

## §4 The layer's theorems (Lean arm)
- **M1** `Σ_M` is `Lawful`: `pTotal` and `boolCanon`.
- **M2** L2's typing, preservation and progress hold at Σ_M.
  - Progress names its fault classes: an INDEX fault (as now) or an ARITHMETIC fault, which is one of §3's operators at its stated
    condition. No other fault is possible.
- **M3** Every scored L2 theorem keeps its STATEMENT for the programs it covered. A program with no `bits` type is read exactly as
  before. This is checked by statement identity against the pre-layer sha, not by a reading.

## §5 The compiler (Lean arm)
- **Representation** (DEFAULT, measured once in the 11-29 spike): a `bits w` value is held ZERO-EXTENDED in one 64-bit word, at S2
  and at S3.
  - After each narrow operation S3 re-normalises: a zero extension by an `and` mask, or a sign extension by `shl` then `sar`. So no
    8-, 16- or 32-bit x86 form is required.
  - A builder may use a narrow form instead. Each such use is recorded per operator, and the theorem is the same.
- **Every x86 form used is in x86lean's differentially tested roster.** A form outside it is declared OUT before the build and
  is never emulated in silence.
- **K-M1** S1, S2 and S3 each stay ONE ∀-program refinement theorem (C1 (a)) over the extended source, with the same endings:
  answer · FAULT · OVERFLOW · RESOURCE. A §3 fault at the source is a FAULT at every stage.
- **K-M2** (**RULED**: one compiler theorem): a program with no `int`-typed arithmetic compiles to code with no OVERFLOW check,
  and so it has no OVERFLOW ending.
  - "`int`-typed arithmetic" means the checked operators `add`, `sub` and `mul` on `int` (L1's `Prim`).
  - An `int` produced only by literals, `toInt_s`, `toInt_u` (w ≤ 32), comparisons and memory is not arithmetic. Literal fit is a
    static check, not a runtime overflow.
  - It is proved by induction over the lowering, never per program.
- **K-M3** The ruled checked compile (ASK 5 (b), S2's roots) is written over ANY S1 program, so it covers the extended S1
  unchanged. Where it does not, the gap is named.

## §6 What would show the work wrong
A layer file written before this object's sha. `bv_decide`, or any axiom outside propext · Classical.choice · Quot.sound, in a
scored file. A scored count moved by the extension. A §3 operator that answers where its stated condition holds, or faults where
it fails: each needs a positive and a negative witness. An x86 form outside x86lean's roster. A Lean build judged by anything but
its `saltbuild EXIT=N` line.
