# PREDICTIONS — STATUS-vir row 755: the HARDENED fault witnesses (the fix packet's part 3 over `--poison-join` terms)

Pinned 2026-12-05 by the 180th vir head on local branch `brownfield-layer`, BEFORE the objects below exist in the tree and before
any build of them (bf-652, the probe, is an attempts/ file built before this pin and committed with it). FIX-PACKET-AUDIT gap 1:
no refutation was over a hardened term. The claim to show: each vulnerable version, translated with a read of a non-byte cell
faulting, still sticks on its bug input (all of whose cells are bytes), so the hardened claims' extra premise `hbyte` hides
neither bug. Template: RefuteCares (row 709) and RefuteUnescD6.

## Measured before the pin (scratch, and one probe build; not predictions)
- **Which term.** The plain refutations are over T's `--layer --no-default --movechk` terms (`_mc`), and the hardened claims' terms
  (`_mcvj`) are `_mcv` + `--poison-join`: both derived by REPRINT (every subset of seven flags containing `--movechk` tried against
  each committed TL file; exactly one flag set, up to `--movechk-formed`, which these terms do not change, reprints each). So the
  hardened refutation terms are `--layer --no-default --movechk --poison-join`: TL_cares_encode_mcj (14 statements more than
  `_mc`: `.ite` 55 → 69, `.load` 23 → 37) and TL_unesc_packed_mcj (7 more: 25 → 32, 14 → 21); no home or tmp path.
- **bf-652** (audit, attempts/RefuteJProbe.lean: the two `_mcj` terms inlined as T printed them, every name qualified;
  `saltbuild EXIT=0`, 0 errors), with the plain `_mc` as the CONTROL: c-ares's writer in p1's room on `\.` is stuck at the plain's
  own probe (cap `bC.length`, index 2) from step **667** (plain **622**: logs/t709-witness.out's figure reproduced), and at the
  plain fuel 800; the hardened writer in a room of NeedC returns NeedC (fuel 1200). sudo's p1 on V1 is stuck at (0, 4) from step
  **209** (plain 182) and on V2 at (`bV2.length`, 4) from **297** (plain 252), both within the plain fuel 500; hardened p1
  finishes on V3, the no-bug input (fuel 800).
- tools/mk_refute_j.py (committed with this pin) into scratch: twelve declarations, the plain files' own text by name under the
  term's and each name's renames (+ `j`), at the plain fuels, in the plain files' namespaces (Brownfield.CR, Brownfield.SRD) so
  `preQ`, `preV1`, `preV2` and the inputs are theirs by import; two controls from the tool's template; the declaration list
  asserted. Its first cut extracted a block of one-line theorems whole (a duplicate `lift_w1j`, a stray `frag_w2`): caught on the
  dry file, the extractor fixed to declaration boundaries and the list assertion added. tools/open_census.py over the dry
  RefuteJ: 0 findings (5,537 declarations).

## The objects (this pin)
- `Brownfield/TL_cares_encode_mcj.lean`: `python3 -I tools/llvm2s1.py object-CARES/cares_encode.O0.ll --layer --no-default
  --movechk --poison-join --lean Brownfield/TL_cares_encode_mcj.lean --name tl_cares_encode_mcj`; `Brownfield/TL_unesc_packed_mcj.lean`:
  the same on object-SUDO/unescape_packed.O0.ll, `--name tl_unesc_packed_mcj`.
- `Brownfield/RefuteJ.lean` and `attempts/RefuteJMutP.lean` (the red) by `python3 -I tools/mk_refute_j.py`.

## Predictions
| id | prediction |
|---|---|
| HR1 | The two TL files are the scratch prints byte for byte; RefuteJ and the red are the dry run byte for byte (`cmp`, four files). |
| HR2 | ONE build (target `Brownfield.RefuteJ`) GREEN at the first build, kernel included: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`; `p1_refuted_j`, `p1_refuted_V1j`, `p1_refuted_V2j` within the three axioms, and `p1Cj`, `controlsCj`, `controlsj` likewise. |
| HR3 | Each hardened refutation's statement is its plain twin's under the term rename alone (`¬ Triple (pre) (raiseT (tl_…_mcj …)) Q`, the same precondition: token diff). |
| HR4 | **The red** (attempts/RefuteJMutP.lean, audit): `p1Cj`'s probe index 2 → 3: **ONE error, at :28:2** (`decide` finds the run stuck at index 2, not 3); `p1Cj` reads `sorryAx` and so does `p1_refuted_j` (it applies `p1Cj`; `refute_of_stuck` reads only its stuck half, so no second error); the sudo refutations and both controls do not. |
| HR5 | Budget ≤ 4 logs at P2, the probe included (bf-652, the green, the red, one spare). No file that existed before this pin is modified: `git diff --name-only --diff-filter=MDR <pin>^..HEAD -- '*.lean' brownfield/tools/` lists 0. |

## What would show this file wrong
a hardened run that does not stick at the plain's probe (the bug moved or vanished under hardening); a `decide` the kernel
cannot finish at the plain fuels; an axiom beyond the three; this file edited after the objects exist, except an addendum.
