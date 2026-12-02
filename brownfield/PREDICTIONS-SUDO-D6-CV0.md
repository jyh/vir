# PREDICTIONS — STATUS-vir row 586, stage 0a: D6's CAP-VAR term (T's emission), in the shape of row 585's stage 0a (PREDICTIONS-STRLCPY-CV0)

Pinned 2026-12-02 by the 131st vir head on local branch `brownfield-layer` (head 794df29). It is pinned BEFORE the emission is written
into the tree and before any build. D6 is sudo's FIXED unescape loop (p2, `unescape_packed_fixed`, rows 548–552). SURVEY-S2B-NEXT puts
it next after strlcpy. Stage 0b (the green triple and value over this term) gets its own pin.

## The object
- **`Brownfield/TL_unesc_packed_fixed_mcv.lean`**, written by
  `python3 -I tools/llvm2s1.py object-SUDO/unescape_packed_fixed.O0.ll --layer --no-default --movechk --cap-var --lean <ABSOLUTE path> --name tl_unesc_packed_fixed_mcv`.
  Its flags are TL_unesc_packed_fixed_mc's (`--layer --no-default --movechk`, the term GreenUnescD6/D6V1/D6V2 are about) plus
  `--cap-var`. T is unchanged at this head.
- **`Brownfield/UnescD6CvProbe.lean`**, StrlcpyCvProbe.lean's shape: `eUv size k := raiseT (tl_unesc_packed_fixed_mcv size k)`, and
  at (size, k) = (4, 2), by `decide +kernel`: `Tm.wfB 2`, `Tm.fnOk` and `Tm.ok2` are true, and the control `Tm.wfB 1` is false.
  (4, 2) is row 548's V1 instance (DI4: `\` NUL `x` NUL, k = 2, size 4). These are syntactic checks, so the instance only has to
  make the term closed.

**Measured before this pin.** The measurement was a scratch script over T's `translate(…, layer, nodefault, movechk, capvar)` that
wrote nothing into the tree. Its dry run passed an absolute scratch path to `lean_file`.
- With `--cap-var`, T's term has 56 letOp (33 `.m`, 15 load, 8 store), 0 cap constants and 23 letE: one per memory op, all 23 of
  which take their cap from the state. Without `--cap-var` it has the same 56 letOp, 2 cap constants and 0 letE. There are 19 blocks.
- The dry run's header reads `Γ₀ = [CAP_from, CAP_user_args] (index 0 first)`, and its def is
  `def tl_unesc_packed_fixed_mcv (ARG_size : Int) (ARG_k : Int) : Code`.
- The entry's state carries `(.var 3)` (CAP_user_args) and `(.var 2)` (CAP_from) under the two letOps. These are the slots where
  GreenUnescD6's `eUnescPacked_eq` has `(.cap ua)` and `(.cap fr)`.
- The dry run is 33,847 B (sha256 7945d197871ac4e0…880a048d). TL_unesc_packed_fixed_mc.lean is 33,145 B.

## Predictions
| id | prediction | how it is read |
|---|---|---|
| UC1 | T exits 0 and writes TL_unesc_packed_fixed_mcv.lean, **byte-identical to the dry run** (the same sha256 as above; the dry run already used this def name). Its header names Γ₀ = [CAP_from, CAP_user_args]. `tl_unesc_packed_fixed_mcv` takes `(ARG_size : Int) (ARG_k : Int)` only. Its size is within 1.10× of TL_unesc_packed_fixed_mc.lean's. | T's rc; `shasum -a 256`; the header; `wc -c` |
| UC2 | **UnescD6CvProbe.lean is GREEN within ≤ 2 builds** (`saltbuild EXIT=0`, 0 errors in both orders). wfB 2, fnOk and ok2 decide `true`, and the control wfB 1 decides `false`. Each has the axioms `[propext]` (strlcpy's receipt), and in every case they are within `[propext, Classical.choice, Quot.sound]`. | EXIT; errors; axioms |
| UC3 | The probe is ≤ 30 lines. It differs from StrlcpyCvProbe.lean only in names, the import, the instance (`eUv 4 2` for `eSv 4`, with two parameters) and the docstring, including its four `#print axioms` lines. | `wc -l`; `diff` read |
| UC4 | In the build log, TL_unesc_packed_fixed_mcv and the probe each build in under 60 s. strlcpy's took 4.7 s and 3.1 s, and this term is 1.53× strlcpy's. | the log's per-module times |

## What would show this wrong
- **wfB 2 false:** a cap is not a Γ₀ variable at the expected index.
- **wfB 1 true:** the control is vacuous, so the wfB 2 green says nothing about the caps.
- **fnOk false:** the dispatcher refers to a Γ₀ cap. That would be an under-the-binder cap, and the cap-var route cannot carry it.
- **ok2 false:** an operand shape that S1/S2 refuse, so stage 0b would have nothing to carry to x86. One example would be the pointer
  return `pair (bool true) o`, which is new against crc32 and strlcpy. My reading of `Atom.ok2` (compiler/VIRC/Fragment2.lean:14)
  says a bool constant passes.
- **A non-identical emission (UC1):** T does not depend only on its input and flags, or a later edit reached T.
