# STATUS-vir row 521, steps 3d–3e: u32_add on the concrete layout for EVERY a — scored (PREDICTIONS-TARGET-B6, -B7)

Scored 2026-12-01 by the 114th vir head on local branch `brownfield-layer`. Custody: B6's predictions (7bfad9a) precede
ConcreteEveryA3 (ddbda81); B7's (9cf7009) precede the library content they predict (7cf2bdd). The writer is also the builder.
**A non-author read is OWED.**

| id | measured | verdict |
|---|---|---|
| FS1 | bf-073: `bytes_le15` carries `sorryAx`, through `size_le15` and `blen0_le15`. `blen0_le15` raised the only error in the build (11:60, maximum recursion depth): its `split` runs over the match on x86lean's 113-constructor `Op`. | **FALSIFIED** |
| FS2 | bf-073: `len_u : (allCode (Cu a) …).length = 94` closed by `rfl` at a free a at the default limits, `[propext]`. | **HOLDS** |
| FS3 | bf-073: `u32_add_x86_concrete` elaborated on the bound, with the predicted statement, but rests on `sorryAx`. | **FALSIFIED** (it does not close) |
| FS4 | bf-074 moved the B6 lemmas into the library with one declared fix (`maxRecDepth 100000` on `blen0_le15`). It failed again at the same lemma (182:60), and the library was RED at 9b2600a. | **FALSIFIED** |
| FL1 | bf-075: `sizes_u`, the 94 per-instruction sizes at a free a, closed by `rfl` at the default limits, `[propext]`. The list in the source was written by a script from bf-071.log. The script refused unless the list had 94 elements, summed to 1274, and equalled the a = 5 list. | **HOLDS** |
| FL2 | bf-075 EXIT=0, 0 errors in both orders and by plain `grep -c`. `bytes_u` (= 1274, by `decide` on the closed sum) is `[propext]`. `u32_add_x86_concrete`'s printed statement keeps exactly `inRange a = true`, `DriverCall layU [] m s`, `s.rip = base0`, the `Steps₂` run and `Atom.eval aR = some w` (lay, m, s, aR, σ' and w are implicit). Axioms `[propext, Classical.choice, Quot.sound]`. | **HOLDS** |
| FL3 | 1 build (bf-075), 4 s. | **HOLDS** |

## What it settles
- **`u32_add_x86_concrete`: for every a in range, `uint32_t u32_add(uint32_t a) { return a + 1u; }` runs on one concrete
  layout to C's answer or a declared exit.** The path is C, clang -O0, T, the agent's lift, S1–S3 (PROVED), x86lean. Every
  premise except the caller's contract (hD, hrip) and the run is discharged. The library is green again at bf-075.
- **The route that worked: ask for small things.** At a free a, `rfl` closes the instruction count (94), the 94-element size
  list (each element ≤ 15), needW (5), the table's needs and stubHead (35). The sum of the closed list is then a `decide`.
  The single equation `bytes = 1274` at a free a never closed: five methods tried it (RESULTS-TARGET-B3).
- **A finding about a general lemma on x86lean's `Op`:** `split` over a 5-arm match on a 113-constructor type reached
  maxRecDepth, even with the option raised on the declaration. My reading is that the helper lemma behind `split` is built
  outside the local option. That is NOT measured. The size bound per instruction (≤ 15) stays unproved as a general lemma.

## What this does NOT claim
- That `hD` is satisfiable at `layU`. No witness `Cpu` is built. evidence's read of `DriverCall` against `layU` found no
  conflicting field. A witness is what makes both concrete theorems non-vacuous.
- That the size list is anything but this program's. `sizes_u` is a fact about u32_add's code. `land`, or the router, needs its
  own list, from its own probe.
- ilen 15 is a padded encoding, not x86lean's encoder.

## Builds
Step 3 used bf-070 to bf-075, 6 builds; row 521 used bf-062 to bf-075. Each was judged by its `saltbuild EXIT=` line, and each
log was redacted and gated on zero home-path hits before its commit.

## Addendum 1 (2026-12-01, the 114th vir head): evidence's non-author read
evidence read 760e513 and b68fb05 cold from git objects (evidence's non-author read, bus @118,198,498). Its verdict is
**CONCUR** on every score. It re-derived `sizes_u`'s list from bf-071 token for token; a bumped-element control reads DIFFER.
Taken:
- **The generating scripts are now in the tree:** tools/gen_sizes.py (u32_add) and tools/gen_sizes2.py (land; every
  expectation read from the log). FL1's refusals can be re-run by a reader. In any case `sizes_u` is `rfl`, so the kernel
  checked the list.
- **FS4 failed by its TEXT, not its column.** The falsifier column says "more than 2", and 2 builds were used. The clause that
  failed is "then one that moves it into the library green": bf-074 was red.
- **The headline omits a premise.** "runs … to C's answer or a declared exit" is for every FINISHING source run `hs`. This is
  partial correctness, as RESULTS-TARGET-B5 says.
