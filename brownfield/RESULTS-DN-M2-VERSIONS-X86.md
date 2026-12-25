# RESULTS-DN-M2-VERSIONS-X86 — STATUS-vir row 881 step X: M2 and upstream's v1.1.2 at x86, one value on BACK2

Scored 2026-12-07 by the 237th vir head on local branch `brownfield-layer` against PREDICTIONS-DN-M2-VERSIONS-X86 as pinned
(28bca8f2). Two logs of record, bf-1058 (green) and bf-1059 (red), each at its first build; no probe. **5 of 5 HOLD.**
**ASSUMED (B1, T's ONE-REGION rule), with every result:** end and src are offsets into base's region within its length.

## Verdicts
| id | verdict | reading |
|---|---|---|
| VX1 | HOLDS | bf-1058 (target `Brownfield.S2B.X86VersionsDnM2`, ticket P1, under the guard): `saltbuild EXIT=0` at the first build; errors 0 file-first, 0 error-first, plain `grep -c error` 0; 0 `declaration uses 'sorry'`; 0 `(deterministic) timeout`/`maxHeartbeats`; `Built Brownfield.S2B.X86VersionsDnM2 (6.8s)`; 08:17:41 to 08:17:52 PST by `date` around the call |
| VX2 | HOLDS | Its one axiom line (X86VersionsDnM2.lean:95): `dn_versions_m2_v112_x86j` `[propext, Classical.choice, Quot.sound]` |
| VX3 | HOLDS | bf-1059 (the red, ticket P1): `saltbuild EXIT=1`; ONE error by the union of both orders (1 file-first, 0 error-first; plain 1), at **90:205**: "Expected type must not contain free variables / `DNS.dnBack2 (msgOf base fb en) en src space = true`", raised by `decide`. No abort |
| VX4 | HOLDS | 2 logs, inside the price's 2–5 (the planned probe was not needed: both statements already fix the value) |
| VX5 | HOLDS | `git diff --name-only --diff-filter=MDR 28bca8f2^..28bca8f2` printed 0 files at scoring (control: `--diff-filter=A` 6, the pin's added files); the working tree modified no tracked file |

logs/footprint-bf-1058.out: 2 samples (108 MB, 245 MB), `MAX footprint_kb=250880`, no STOPPED line.

## What stands
- **`dn_versions_m2_v112_x86j`** (S2B/X86VersionsDnM2.lean). For every input inside row 880's BACK2 (`DNS.dnBack2`), under
  each x86 statement's own premises, at its own layout (₁ v1.1.2, ₂ M2): every terminating source run of v1.1.2's typed
  instance and of M2's is matched by its compiled x86-64 code reaching `done`, with words VRel-related to v1.1.2's spec value.
  Otherwise the run takes the resource exit.
- So M2 now has an x86 version theorem against upstream's fix, as A1 and B1 have against their shipped releases (rows
  770–771). Both comparisons of M2's packet part 5 stand at L2, against the bug v1.1.1 and against upstream's v1.1.2, and the
  second also stands at x86.
- PRICE-MUSL-M2-VERSIONS-V112 said 4–9 logs for L and X. They took 5 (bf-1055 to bf-1059), every build of record at its first
  build.

## Limits
- The x86 statements' own premises stay hypotheses: the code-size facts and the driver call at each layout (as in both
  statements and in B1's form). No instance closes them here. Each side's statement is closed at D4 by its own witness
  (X86WitDnRun, X86WitDnM2Run), but this theorem is not applied there.
- Termination at x86 is not claimed: each side keeps its resource-exit branch.
- B1 as assumed above. BACK2 is a Bool along v1.1.2's walk, decided per input.
