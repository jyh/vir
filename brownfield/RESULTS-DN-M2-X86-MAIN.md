# RESULTS-DN-M2-X86-MAIN — STATUS-vir row 877 step main: M2's two x86 statements reach `done` at one instance (no hypothesis, no resource exit)

Scored 2026-12-07 by the 237th vir head on local branch `brownfield-layer` against PREDICTIONS-DN-M2-X86-MAIN as pinned
(358ae7e1). Two logs of record, bf-1053 (green) and bf-1054 (red), after one declared probe (bf-1052), each at its first build.
**6 of 6 HOLD.** **ASSUMED (B1, T's ONE-REGION rule), with every result:** end and src are offsets into base's region within
its length.

## Verdicts
| id | verdict | reading |
|---|---|---|
| MA1 | HOLDS | bf-1053 (target `Brownfield.S2B.X86WitDnM2Main`, ticket P1, under the guard): `saltbuild EXIT=0`; errors 0 file-first, 0 error-first, plain `grep -c error` 0; 0 `declaration uses 'sorry'`; 0 lines naming `(deterministic) timeout` or `maxHeartbeats`; `Built Brownfield.S2B.X86WitDnM2Main (2.6s)`; 07:57:28 to 07:57:31 PST by `date` around the call |
| MA2 | HOLDS | Its own 3 axiom lines (X86WitDnM2Main.lean:35–37: `okDnM2`, `dnM2_x86j_value_main_d4`, `dnM2_x86j_out_main_d4`), each `[propext, Classical.choice, Quot.sound]`. `WDnM2K` occurs on 5 lines of the log: these 3 and the two `#check` lines. (The log holds 1,071 `depends on axioms` lines in all: lake replays its imports' messages.) |
| MA3 | HOLDS | `tools/log_msg.py` at X86WitDnM2Main.lean:33 and :34 (logs/log-msg-bf-1053-33.out, -34.out): 1 message each, `ResWhy` 0, `ResExit` 0, `∃ mm` 1. Each prints as `∃ mm ws m', …`: the main side only. The control (logs/log-msg-control-1049.out) reads `ResWhy` 1 and `ResExit` 1 on step R's closed form, and 0 messages at an empty site |
| MA4 | HOLDS | logs/footprint-bf-1053.out: 1 sample (329 MB), `MAX footprint_kb=336896`, no STOPPED line. One sample in a 3-second build: a lower bound on the peak |
| MA5 | HOLDS | bf-1054 (the red, fuel 1, ticket P1): `saltbuild EXIT=1`; one error by the union of both orders (1 file-first, 0 error-first; plain `grep -c error` 1), at **21:91**: "Tactic `decide` proved that the proposition `okRun layDnM2 (lower2T ΓdnM2 (eTyDnM2 11 4 2) []).2 1 s0DnM2 = true` is false". A clean failure, no abort. Its 3 `sorry` hits are the three axiom lines naming `sorryAx` (the failed `okDnM2` and its two dependents). Peak footprint 264,192 KB over one sample |
| MA6 | HOLDS | `git diff --name-only --diff-filter=MDR 358ae7e1^..358ae7e1` printed 0 files at scoring (control: `--diff-filter=A` lists 12 added files); the working tree modified no tracked file, only the new logs untracked |

## What stands
- **`dnM2_x86j_value_main_d4`**: at S1b's D4 contents (base, 11 bytes at 0x0C000000; dest, 2 cells of 170 at 0x0D000000;
  `eTyDnM2 11 4 2`), there is a step count at which the x86-64 code compiled from the agent-written musl fix M2's
  `__dn_expand` reaches a state R3-related to the word run's `done`, whose words are VRel-related to the source run's value.
  There is no hypothesis and no resource-exit branch. **`dnM2_x86j_out_main_d4`** says the same together with base's and dest's
  cells read back from the x86 memory.
- So all three agent-written fixes (A1, B1, M2) now have an x86 statement whose main side is reached at a closed instance.
- The walk (493 word steps) is decided by the kernel at fuel 600 in a 2.6 s module build at about 0.33 GB. v1.1.2's walk at the
  same contents: 601 steps, fuel 700, 3.2 s, 0.31 GB (RESULTS-DN-X86-MAIN).
- The generator is v1.1.2's by a 30-rule exact rename; X86WitDnM2Main.lean differs from v1.1.2's X86WitDnMain.lean by the
  rename, the fuel and the probe's figures in its header.

## The price
PRICE-MUSL-M2-X86 said 1–3 logs for step main (v1.1.2's 3); it took 3 (bf-1052 to bf-1054), none spent on a slip. M2's x86
chain whole is bf-1028 to bf-1054, **27 logs**, inside the page's 12–29 (v1.1.2's 32). The witness with its main side, M to
main: 15 logs (C 3, B 4, M 1, R 3, G 1, main 3) against the price's 5–12 for those steps (v1.1.2's 16).

## Limits
- ONE instance (D4's contents at moved addresses). The parametric statements keep their premises and their resource-exit branch.
- This row does not regenerate the hardened headline list (both M2 rows read GROUNDED at row 876, on their parametric form).
- B1 as assumed above.
