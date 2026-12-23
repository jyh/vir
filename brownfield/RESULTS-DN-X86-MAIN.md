# RESULTS-DN-X86-MAIN — STATUS-vir row 858 step A: musl's two x86 statements reach `done` at one instance (no hypothesis, no resource exit)

Scored 2026-12-07 by the 219th vir head on local branch `brownfield-layer` against PREDICTIONS-DN-X86-MAIN as pinned
(53f27432). Two logs of record, bf-993 (green) and bf-994 (red), after one declared probe (bf-992). **6 of 6 HOLD.**
**ASSUMED (B1, T's ONE-REGION rule), with every result:** end and src are offsets into base's region within its length.

## Verdicts
| id | verdict | reading |
|---|---|---|
| A1 | HOLDS | bf-993 (target `Brownfield.S2B.X86WitDnMain`, ticket P1, under the guard): `saltbuild EXIT=0`; errors 0 file-first, 0 error-first, plain `grep -c error` 0; 0 `declaration uses 'sorry'`; 0 `(deterministic) timeout`, 0 `maxHeartbeats`; `Built Brownfield.S2B.X86WitDnMain (3.2s)`; 01:25:17 to 01:25:21 PST by `date` around the call |
| A2 | HOLDS | Its own 3 axiom lines (X86WitDnMain.lean:35–37: `okDn`, `dn_x86j_value_main_d4`, `dn_x86j_out_main_d4`), each `[propext, Classical.choice, Quot.sound]`. (The log holds 958 `depends on axioms` lines in all: lake replays its imports' messages.) |
| A3 | HOLDS | `tools/log_msg.py` at X86WitDnMain.lean:33 and :34 (logs/log-msg-bf-993-33.out, -34.out): 1 message each, `ResWhy` 0, `ResExit` 0, `∃ mm` 1. Each prints as `∃ mm ws m', …`: the main side only. The control (logs/log-msg-control-989.out) reads `ResWhy` 1 and `ResExit` 1 on step R's closed form |
| A4 | HOLDS | logs/footprint-bf-993.out: 1 sample (303 MB), `MAX footprint_kb=310272`, no STOPPED line |
| A5 | HOLDS | bf-994 (the red, fuel 1, ticket P1): `saltbuild EXIT=1`; one error by the union of both orders (1 file-first, 0 error-first; plain `grep -c error` 1), at **21:81**: "Tactic `decide` proved that the proposition `okRun layDn (lower2T Γdn (eTyDn 11 4 2) []).2 1 s0Dn = true` is false". A clean failure, no abort. Peak footprint 227,328 KB |
| A6 | HOLDS | `git diff --name-only --diff-filter=MDR 53f27432^..HEAD` printed 0 files at scoring, before this commit and again after it |

## What stands
- **`dn_x86j_value_main_d4`**: at S1b's D4 contents (base, 11 bytes `[3, 192, 5, 1, 1, 128, 0, 5, 192, 5, 5]` at 0x0C000000;
  dest, 2 cells of 170 at 0x0D000000; `eTyDn 11 4 2`), there is a step count at which the x86-64 code compiled from musl
  v1.1.2's `__dn_expand` reaches a state R3-related to the word run's `done`, whose words are VRel-related to the source run's
  value (DnClaim's 32-bit return). There is no hypothesis and no resource-exit branch. **`dn_x86j_out_main_d4`** says the same
  together with base's and dest's cells read back from the x86 memory.
- The walk (601 word steps) is decided by the kernel at fuel 700 in a 3.2 s module build at about 0.3 GB. The source run (575
  steps, row 856 step R) took 8.2 s at 2.7 GB.
- The price (PRICE-MUSL-DN-X86-WITNESS, step A) said 2–4 logs; step A took 3 (bf-992 to bf-994), none spent on a slip. The
  witness whole, M to A: 16 logs (M 1, C 3, B 5, R 3, G 1, A 3) against the price's 11–20 with A.

## Limits
- ONE instance (D4's contents at moved addresses). The parametric statements keep their premises and their resource-exit branch.
- This row does not regenerate the hardened headline list (both musl rows read GROUNDED at row 857, on their parametric form).
- B1 as assumed above.
