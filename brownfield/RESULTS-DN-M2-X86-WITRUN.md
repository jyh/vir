# RESULTS-DN-M2-X86-WITRUN — STATUS-vir row 876, steps M and R: M2's source run in the kernel, and its two x86 statements CLOSED

Scored 2026-12-07 by the 236th vir head against PREDICTIONS-DN-M2-X86-WITRUN as pinned (38f25849). Two logs of record, bf-1049
(green) and bf-1050 (red), after two declared probes (bf-1047, step M; bf-1048, step R), each green at its first build.
**All seven predictions HOLD** (MR3 on one footprint sample: a lower bound, see its row). **ASSUMED (B1, T's ONE-REGION rule),
with every result:** end and src are offsets into base's region within its length.

## Verdict
- **The agent-written musl fix M2's two x86 statements are CLOSED at one instance** (Brownfield/S2B/X86WitDnM2Run.lean,
  namespace `Brownfield.WRDnM2K`): `dnM2_x86j_value_closed_d4` and `dnM2_x86j_out_closed_d4` have no hypothesis left. So the
  premises of M2's X1 and X2 can all hold at once: neither is vacuous. The instance is S1b's D4 contents at placed addresses
  (base 11 bytes at 0x0C000000, dest 2 cells of 170 at 0x0D000000), `eTyDnM2 11 4 2`, CodeDnM2's code facts, X86WitDnM2's
  layout, machine and M2's spec result at walkM2_ends' fuel.
- **The source run is one kernel decision:** `endB (run₂ 550 cfgDnM2) = true` by `decide +kernel`. Step M's interpreter counted
  468 steps to the `ret` (bf-1047), and 550 is derived from it (× 1.12, rounded up to 50). X86WitW4Run's generic `of_endB`,
  imported and not copied, turns it into the run's end and its value.
- **M2's runs are shorter than v1.1.2's at the same contents:** source 468 steps against 575, word machine 493 against 601
  (bf-1047 beside bf-979), as the price's map expected (M2's blocks thread fewer live values: no iteration counter, no `dend`).
- **It is cheap:** X86WitDnM2Run built in 6.2 s (v1.1.2's X86WitDnRun: 8.2 s).
- What each closed statement says is still a DISJUNCTION: the x86 run reaches `done` with the related words (and, for `out`,
  base and dest read back), OR it takes a resource exit. Removing the resource-exit branch is the walk (row 877).

## The predictions, scored
| id | measured | verdict |
|---|---|---|
| MR1 | bf-1049 `Brownfield.S2B.X86WitDnM2Run` under tools/footprint_guard.sh: `saltbuild EXIT=0`; 0 errors (`:L:C:` 0, `^error` 0); 0 `sorry`; 0 lines naming `(deterministic) timeout` or `maxHeartbeats`; `Built Brownfield.S2B.X86WitDnM2Run (6.2s)` | **HOLDS** |
| MR2 | bf-1049's own axiom lines (X86WitDnM2Run.lean:47–49, `WRDnM2K` in each), exactly three: `endDnM2`, `dnM2_x86j_value_closed_d4`, `dnM2_x86j_out_closed_d4`, each `[propext, Classical.choice, Quot.sound]` | **HOLDS** |
| MR3 | logs/footprint-bf-1049.out: ONE sample, 383 MB (MAX 392,192 KB), under 8 GB. **LIMIT:** the guard samples every 5 s and the build ended within its first interval, so this is a LOWER bound on the peak, not the peak. Beside it: bf-1048, the same declarations in the probe file, read MAX 2,155,520 KB over two samples | **HOLDS** (one sample) |
| MR4 | bf-1050 `attempts/X86WitDnM2RunRed.lean`, after bf-1049: `saltbuild EXIT=1`; ONE error over the two forms (`:L:C:` 1, `^error` 0) at **26:57**, "Tactic `decide` proved that the proposition `endB (run₂ NDnM2 cfgDnM2) = true` is false". No abort. Its 3 `sorry` hits are the three axiom lines naming `sorryAx` (the failed `endDnM2` and its two dependents), as in v1.1.2's red bf-990 | **HOLDS** |
| MR5 | `git diff --name-only --diff-filter=MDR 38f25849^..38f25849`: 0 files (control: `--diff-filter=A` lists 14 added files); the working tree modifies none since | **HOLDS** |
| MR6 | 4 logs for steps M and R: bf-1047 (step M's probe), bf-1048 (step R's probe), bf-1049, bf-1050 | **HOLDS** |
| MR7 | A fresh regeneration into scratch (step M's `OUT`, step R's `--probe`, then `--promote logs/bf-1048.log --outdir`): 4 of 4 `cmp` 0 | **HOLDS** |

The counts are re-derivable from the logs: `grep -cE ':[0-9]+:[0-9]+: error'`, `grep -cE '^error: .*:[0-9]+:[0-9]+:'` and
`grep -c sorry` on each, beside its `saltbuild EXIT=` line. None of the four logs carries a home-directory path (`grep -c -F`
over each: 0). bf-1049 carries two warnings from X86WitDnM2Run.lean, the two `def`s' "is a proposition; use `theorem`"
(41:0, 42:0), as X86WitDnRun's do.

## The witness so far, and the price
PRICE-MUSL-M2-X86 priced M C B R G at **4–9** logs (v1.1.2's actual 13). Measured: C 3 (bf-1040..1042), B 4 (bf-1043..1046),
M 1 (bf-1047), R 3 (bf-1048..1050): **11 logs before step G**, past the price's upper bound. Each step's count tracks v1.1.2's
(M 1, C 3, B 5, R 3); the page's range was low for this chain. Step M was not in the 235th head's STATUS row (it read
"C and B DONE, R next"); step R's generator needs step M's count, so M was taken first, here.

## Limits
- ilen15 is x86lean's coarse length model, as in every witness here. One instance; the parametric statements keep their premises.
- Step M's counts are the interpreter's at a probe-local store with D4's contents (v1.1.2's form); the kernel's `endDnM2` at
  X86WitDnM2's own store is what the closed statements rest on.
- **Closed is not grounded.** harness/headline_apps.py grounds a listed theorem only through a library `example` that applies
  it; a closed `def` grounds nothing (a seat card). Step G regenerates the hardened headline list at a sha before
  the ground (M2's rows OPEN) and at the ground's sha (GROUNDED).
