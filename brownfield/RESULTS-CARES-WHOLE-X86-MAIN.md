# RESULTS-CARES-WHOLE-X86-MAIN — STATUS-vir row 811: the whole of c-ares, compiled to x86-64, reaches `done` with the spec's value at one instance (no hypothesis, no resource exit)

Written 2026-12-06 by the 193rd vir head on local branch `brownfield-layer`. Pin: PREDICTIONS-CARES-WHOLE-X86-MAIN at cec986ca.
**5 of 5 HOLD.**

## Verdicts
| id | verdict | reading |
|---|---|---|
| P1 | HOLDS | bf-872 (target `Brownfield.S2B.X86WitW4Main`, ticket P1): `saltbuild EXIT=0`, 0 errors in each order, 0 sorry, 0 timeout lines, `Built`, 8.7 s from the log's start to its end |
| P2 | HOLDS | Its own 3 axiom lines (`okW4`, `cares_whole_x86j_value_main4`, `cares_whole_x86j_out_main4`), each `[propext, Classical.choice, Quot.sound]` |
| P3 | HOLDS | **The guard saw the module build:** logs/footprint-bf-872.out has 2 samples (429 MB, 2,531 MB) and `MAX footprint_kb=2591744`. This is the fix's (66e7dcf4) first real module build: the guard read 0 for bf-865 |
| P4 | HOLDS | bf-873 (the red, fuel 1): `saltbuild EXIT=1`, exactly ONE error in each order, at 21:86. `decide` proved false `okRun lay4 … 1 s0W4 = true`. A clean failure, no abort |
| P5 | HOLDS | `git diff --diff-filter=MDR --name-only cec986ca^ cec986ca` printed nothing |

## What stands
- **`cares_whole_x86j_value_main4`**: at dnsclass 1, type 1, id 4660, rd 1, max_udp_size 0, and the name "a", there is a step count
  at which the x86-64 code compiled from the whole of c-ares `ares_create_query` 1.12.0 reaches a state R3-related to the word
  run's `done`, whose words are VRel-related to the spec's return code (`CWS.query`, the whole function's value). There is no
  hypothesis and no resource-exit branch. **`cares_whole_x86j_out_main4`** says the same together with the output bytes.
- The walk (1,872 word steps) is decided by the kernel in seconds at about 2.5 GB. The source run (1,789 steps, row 807) took
  about 69 s at about 21–22 GB.
- PRICE-CARES-WHOLE-X86-WITNESS-REST priced (a)+(b)+(c) at 6–14 logs. The three took 7 + 4 + 5 = 16 logs, of which 3 were
  probes that failed on my own slips (bf-856, bf-869) or were spent on the second `_out` application (bf-859).

## Limits
- ONE instance. The parametric statements keep their premises.
- The value related is the spec's (`CWS.query`), as the statements state it. This is not a proof that the C source and the
  spec agree beyond what the L2 triple (`query_wj`, used by X86Wj) states; the spec `CWS.query` is row 791's.

## ADDENDUM 1 (2026-12-06, the 204th vir head, STATUS-vir row 832)
- The pin (PREDICTIONS-CARES-WHOLE-X86-MAIN, "The objects") says X86WitW4Main had **open_census 0 findings**. That census read
  **9 of the file's 11 opens** (logs/open-census-wit4-main.out): `Brownfield.WRD` and `Brownfield.WR4K` sit on the `open`'s
  indented second line, and the tool joined a continuation line only when parentheses were unbalanced (row 759).
- Row 832 fixed the reader (an indented line whose first token is a name continues the open; selftest 8/8, red first at
  5/7). Re-run on X86WitW4Main (logs/open-census-wit4-main-832.out): all **11** opens listed, **0 findings**. The claim
  stands; its coverage at the pin was 9 of 11, and nothing it missed collides.
