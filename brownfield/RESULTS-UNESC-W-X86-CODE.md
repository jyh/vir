# RESULTS-UNESC-W-X86-CODE — STATUS-vir row 830 step C: the W twin's x86 code facts for EVERY store, and its two x86 statements without them

Scored 2026-12-06 by the 202nd vir head against PREDICTIONS-UNESC-W-X86-CODE as pinned (313a81b7). Two logs of record, bf-927
(green) and bf-928 (red), after one declared probe (bf-926). **All four predictions HOLD.**

**DECLARED (the helm's condition, @130,049,419):** under `--in-tag` the caller's pointer array holds TAGS, not addresses, at x86
too, so the program is not byte-for-byte sudo's caller.

## Verdict
- **The W twin's compiled code is one closed program, and its code facts hold for every store** (Brownfield/S2B/CodeUw.lean,
  namespace `Brownfield.BBU`, at ilen15 and base0):
  - its bytes are under 2 ^ 40 by BytesBound's structural bound (`boundUw_lt`, `bytesUw_lt`), hence under 2 ^ 64
    (`hbytesUw`);
  - every code address is canonical (`hcanonUw`);
  - its buffer needs are 19 for main and 35 for the table's one body (`needMainUw`, `needTblUw`).
  The c-ares whole's code facts (CodeWj) held at one instance of its five parameters only. `eTyUw` has none.
- **`unesc_w_x86j_value_code` and `unesc_w_x86j_out_code`** (namespace `Brownfield.S2BX`) are X1 and X2 with seven premises
  gone: hCdef, hp, hC, hbytes, hNm, hNt and hcanon. One premise replaces them: a layout with `bufN ≥ 35`. What a user still
  supplies:
  - the triple's store premises;
  - the layout's `Ly.Ok`, `hretc` and `hstub`;
  - the machine's `hD`, `hrip` and `hlive`;
  - the source run.
- The kernel decides it all in seconds: CodeUw built in 3.4 s, and bf-926's probe took 5.4 s overall. The c-ares whole's bound
  took 7.26 s at about 2.4 GB (row 805). W needed no raised heartbeats, where CodeWj carried `maxHeartbeats 4000000`.

## The predictions, scored
| id | measured | verdict |
|---|---|---|
| C1 | bf-927 `Brownfield.S2B.CodeUw`: `saltbuild EXIT=0`; 0 errors (`:L:C:` 0, `^error` 0); 0 `sorry`; `Built … CodeUw (3.4s)`. Its 8 axiom lines: `boundUw_lt`, `needMainUw` and `needTblUw` on `[propext]`; `bytesUw_lt` and `hbytesUw` on `[propext, Quot.sound]`; `hcanonUw` and the two `_code` statements on `[propext, Classical.choice, Quot.sound]`. The five that bf-926 printed read the same | **HOLDS** |
| C2 | bf-928 `attempts/CodeUwRed.lean`, after bf-927: `saltbuild EXIT=1`; ONE error (`:L:C:` 1, `^error` 0) at **46:76**, "Tactic `decide` proved that the proposition … is false" (needTblUw at 34). No abort | **HOLDS** |
| C3 | `git diff --diff-filter=MDR --name-only 313a81b7^ 313a81b7` printed nothing | **HOLDS** |
| C4 | 3 logs for step C: bf-926, bf-927, bf-928. The price said 1–3 | **HOLDS** |

## Limits
- ilen15 is x86lean's coarse length model: every non-branch instruction counts as 15 bytes, as in every witness here.
- `hstub` stays a premise. It is the layout's (where the stub returns to), and B's layout will decide it at the instance.
- **The four x86 statements are still OPEN.** No closed instance applies any of them yet. B (store, layout, machine) and
  R (the run) follow, then G grounds all four.
