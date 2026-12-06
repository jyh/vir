# PRICE-SUDO-SETCMND-B — STATUS-vir row 815: sudo's `set_cmnd` loop with its pointer array, the next real function (no Lean)

Written 2026-12-06 by the 194th vir head on local branch `brownfield-layer`, after rows 783–811 (the c-ares whole through x86 by
SURVEY-MEMORY-C's A + B-narrow). Nothing here is a prediction; §1 is measured, the rest is read or estimated and says so.

## 1. What T says today (measured, Python only)
`python3 -I tools/llvm2s1.py object-SUDO/unescape.O0.ll --layer --no-default --cap-var --heap-cap --out-tag --gep-chain` (the
c-ares whole's accepting flags), with or without the hardened `--movechk --poison-join --movechk-formed`, and the same for
`unescape_fixed.O0.ll`: **REJECTED, `ptr slot from holds 12, which is not a region base`.** `%12` is IR line 77,
`%12 = load ptr, ptr %11` (`from = *av`), stored into the `from` slot at line 78. So `--heap-cap` now takes the malloc (G1,
SURVEY-SUDO's old first refusal); T's FIRST refusal is G4, a pointer loaded from data. That is the first refusal only: the rest of
the function is not read by T past it.

## 2. The function, against the c-ares whole (counted by grep on the two .ll files)
| | sudo `unescape.O0.ll` | c-ares `cares_create_query_whole.O0.ll` |
|---|---|---|
| instruction lines | 99 | 341 |
| `load ptr` / `store ptr` (slots and data) | 21 / 15 | 62 / 22 |
| calls | 3: `strlen`, `malloc`, `isspace` | 10 |
It is CVE-2021-3156's loop (`from[0] == '\\'` then `from++` past a final NUL). What exists for it: `--heap-cap` (malloc), the
`strlen` rule (the c-ares whole's G8), and the sudo rows so far: D6's k arguments packed in ONE region (SURVEY-SUDO-D6) through
x86 at row 586, and the narrowed files' values through x86 (p1 at row 705; the hardened twins on the 33-row list). What does not: G4, and an `isspace` rule (SURVEY-SUDO's D4 inlined
the C locale's definition by hand; T has no rule).

## 3. G4 without touching l2 (BF2: l2 is imported and never edited)
SURVEY-SUDO routed "pointers held in memory" to the Captain as an OBJECT fork (an L2 cell holding a cap), not taken; D6 is the
in-lane route that DROPS the pointer array ("a bug in how av is walked cannot be seen"). The c-ares whole then showed a third way
for the STORE side: B-narrow's out-tag (a stored pointer becomes an Int TAG in the cell). Its dual covers the LOAD side:
- **IN-TAG (recommended, a branch, reversible):** a ptr-typed DATA cell holds an Int TAG: 0 for NULL, j for the j-th of K caller
  string regions, each a Γ₀ cap `CAP_s1 … CAP_sK` as `--heap-cap`'s buffer is. `*av` as a test reads tag ≠ 0; `from = *av` reads
  the tag and a K-way dispatch (`if t = 1 then CAP_s1 else …`, fault past K) puts that cap in the `from` slot. The array is a
  caller region of K + 1 Int cells. No new L2 op: Int compares, `ite`, Γ₀ caps and cap-valued state slots all exist. Unlike D6
  it KEEPS the walk: `av++`, the NULL terminator, the two passes (sizing, copy).
  **Declared change:** the caller's array holds tags, not addresses, at x86 too (S3 compiles the VIR term). The same class as the
  c-ares whole's out-tag deviations (CARES-WHOLE-SUMMARY, W4–W6).
- **Offset dispatch:** `CAP_sj` chosen by av's offset, the cells read only for NULL. Less faithful (the loaded value chooses
  nothing). Not recommended.
- **B proper** (an L2 cell holding a cap, or a checked cap-forming op): an l2 change, so outside BF2; SURVEY-SUDO's fork, his.

## 4. The route and its price (an ESTIMATE from the c-ares whole, not a measurement)
1. T: `--in-tag` and an `isspace` rule (the C locale, declared), each red first in T's selftest; then T's acceptance of both
   files at the c-ares flags + `--in-tag`. Python only, 0 logs.
2. The S2B stages (statics, typed lift, CV0/CV) by the existing generators: 6–10 logs.
3. The L2 value and safety proof of the fixed file (1.9.5p2), the inner loop ported from D6's: 10–20 logs.
4. x86: G and G_mem at one closed instance (K = 2), StoreUnion's generic store (K + 2 regions): 8–15 logs.
5. The unfixed file (1.9.5p1): its refutation at an instance with a trailing backslash, the oracle's witness (D6's W2 shape).
**Total 25–50 logs.** The scale is the c-ares whole's: bf-699 → bf-873, about 175 logs over rows 783–811 for a 341-line
function, some of them other rows, before its generic tools existed. RISK: T's dispatch grows the term by K blocks, and a
per-K proof is per instance; a ∀-K statement is unpriced.

## Recommendation
**IN-TAG at K = 2, the fixed file first**, starting with step 1 (T, red first). Of the in-lane routes, this is the one that keeps
the pointer array that D6 drops. WRONG IF: T's next refusal after `--in-tag` is not `isspace` or the sizing loop's `strlen(*av)`
(then the page under-read the function); or the helm reads the tag array as the object fork SURVEY-SUDO routed to him (then it
waits for his word, and D6 stands as the in-lane form).
