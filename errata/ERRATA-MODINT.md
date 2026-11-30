# ERRATA — OBJECT-MODINT (frozen at ad38799)

Each erratum is written BEFORE the act it governs and is never edited afterwards. The object itself is not edited.

## E1 (2026-11-30, the 106th head, before any layer file): §0's reach was stated by layer name, not by dependency
§0 says that L2 and S1–S3 are extended in place, and that L3–L5 are OUT. That names three layers, but an in-place change to
`l2/` reaches every lake project that depends on it by PATH. That population was not derived when §0 was written. It is derived
here from the lakefiles at ad38799 (`path = "../…"` in each tracked `lakefile.toml`), not typed:
- **On the layer's path, so built and kept green by the layer:** `l2` · `compiler` (→ l2) · `bridge` (→ compiler) · `s3` (→
  compiler, bridge). `bridge` was missing from §0's list.
  - It joins MI4's population: no scored root of `bridge/` has its statement text edited.
  - Its builds count to S3, as MI1's "attributed by the file its commit touches" rule already says.
- **Downstream and OUT of the layer:** `deflate` (→ l2) · `l3` (→ l2) · `l4` (→ l3) · `l5` (→ l3, deflate) · `k5` (→ compiler,
  deflate) · `k7` (→ compiler, l3, k5, s3). `deflate`, `k5` and `k7` were not named in §0. Left as they are, they would build
  against the extended `l2` and `compiler`, and nothing in the layer's scope keeps them green.
  - **DEFAULT:** on the layer branch, each of the six re-points its in-repo path dependencies to a git dependency on
    `github.com/jyh/vir` at the pre-layer sha (859bce8), with the same `subDir`. The lakefile and the manifest are edited by
    hand, never by a bare `lake update`. So each of the six builds exactly the sources it built before, and its scored results
    stay where they are.
  - The re-pin lands with the layer's first pull request. Each of the six then gets one `saltbuild` at the pin (logged `ml-pin-<p>`,
    counted beside MI1, never in it). A project that does not build at the pin is a declared limit, named with its error. It is
    never left broken in silence.
- **Not reached:** `l1` (l2's own dependency; never edited); `lean` · `virp` · `x86compose` · `compose` (no path to `l2`).

## E2 (2026-11-30, the 106th head, before any layer file): every layer operator goes in O; P stays L1's `Prim`
§2 places the total operators in P ("total, so they enter P"). Totality PERMITS P, but it does not require it. In this tree, Σ₂'s
P is L1's own `Prim` type (l2/VIRL2/Sig2.lean). Widening it to a sum would re-type every site that matches on it: 13 + 24 in
`l2/VIRL2`, 18 + 30 in `compiler/VIRC` (`git grep -c -F` of `L1.Prim` and `.prim`), and 336 + 318 in `k7`. §3's faulting
operators extend O in any case.
- **DEFAULT:** all of §2's and §3's operators go in O under ONE constructor, `Op.m (q : MOp)`. Each MOp carries its width, its
  argument types and its result type, and has one semantic function `MOp.apply`.
  - L2 gains one typing rule, one `opStep` case, one preservation case and one progress case. That holds whatever the number of
    operators, because the rule is generic in `q`.
  - The total operators never fault, and that is a theorem (for a total q at arguments of its argument types, `MOp.apply q cs`
    is `some` of a constant of its result type), not a reading.
  - P is unchanged, so M1's `Sig.Lawful` is the existing proof, and the `int` arithmetic that K-M2 is about stays exactly where
    it is.
- **The cost, declared:** a layer operator is a STATEMENT (`letOp`), never an atom, so it cannot nest inside an expression. A
  program names every intermediate result, in A-normal form. That is LLVM IR's own shape (one instruction, one result), and it is
  what the brownfield translator emits. A specification writer pays it.
- Everything else in §2 is unchanged: the operators, their semantics, and `toInt_u` only for w ≤ 32.
