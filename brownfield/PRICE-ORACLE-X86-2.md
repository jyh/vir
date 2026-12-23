# PRICE — the oracle's missing arms (STATUS-vir row 867, from row 784's re-measure)

Written 2026-12-07 by the 233rd vir head on local branch `brownfield-layer`. No Lean, no run: a price, not a result. Every
figure below is quoted from the committed file named beside it. The form is PRICE-ORACLE-X86's arm O1: clang `-arch x86_64`
under Rosetta, at the native harness's flags (ASan, -O0) AND at -O2 with ASan, compared on each input with the value a GROUNDED
x86 theorem proves our compiled code returns. O1's limits stand unchanged (Rosetta translates, it is not an x86-64 processor;
outputs on a corpus, not a simulation; nothing is compared outside a theorem's domain).

## What is missing (measured for row 784: brownfield/logs/o111-state-996dc7c7.out)
The six RESULTS-ORACLE files cover the 23 hardened theorems of 12-05. Since then:
- **(a) Three programs proved through x86 have no arm:** c-ares's whole `ares_create_query` 1.12.0 (`cares_whole_x86j_value`,
  `_out`), sudo's set_cmnd W twin (`unesc_w_x86j_value`, `_out` and their `_code` forms) and musl v1.1.2's `__dn_expand`
  (`dn_x86j_value`, `_out`).
- **(b) Two `_out` statements whose bytes no arm compares:** `strlcpy_x86j_out` (tools/strlcpy_oracle_x86.py, its LIMITS: "the
  dst bytes are not compared") and `sumcopy_x86j_out` (tools/sumcopy_oracle_x86.py compares the sum). The c-ares arm's OA3
  already compares the writer's bytes with `enc`'s; the sudo arm compares spec's bytes.
- What each `_out` states (X86OutSvj.lean, X86OutSfj.lean docstrings): the CPU's word at each cell of the output region "is the
  final store's". The bytes' closed form is the L2 statement's: strlcpy's dst is `cpy` (GreenStrlcpyV2.lean:12); sum_copy's
  region is `cpyF` over **pb, the 16-cell buffer passed as a caller-provided region standing for the FRAME** (X86OutSfj: "the
  proved code does not carve it from rsp").

## The arms, per program
| arm | the proved value | native harness and spec mirror (reused by path) | census | new work | estimate |
|---|---|---|---|---|---|
| **M musl v1.1.2** | DnClaim's return and dest's cells (dnSpec), under B1, SpaceOK, MsgLen, Bytes | object-MUSL/dn_census.py (build, cases, runner), tools/dn_spec.py (the mirror; its control `--mutant clamp256`) | 611 cases, "0 disagree" natively; the control "2 disagree" (T3, T4) (object-MUSL/dn-spec-843.out) | one tool: dn_native.c + dn_expand_fixed.c built `-arch x86_64` twice; RET and DEST cells against the mirror; the clamp256 control at both builds | 1–2 h |
| **C c-ares whole** | `CWS.query`'s return code; `_out`: the buffer | tools/cares_whole_spec.py (mirror + driver: rc, *buflenp, *bufp set, the bytes), tools/cares_w_check.py (the W file tied to the verbatim) | "cases=21908 disagreements=0", 5,477 names, M1–M3 each red (logs/cares-whole-spec.out) | one tool; build BOTH the W file (the IR's source) and the verbatim (what ships): the theorem's heap is a capability, the C calls malloc | 1–2 h |
| **W sudo W twin** | `(true, 0)` and the heap's bytes `joinW`, under the caller's tags, s1's and s2's first zeros, heap of sizeW | object-SUDO/run_w_native.py (w_native.c + both twins, ASan) | **21 rows** (object-SUDO/w.native.txt): 13 of the fixed twin (p2), 9 of them returning a string; 8 of p1 | a pair census first (s1 × s2 over sudo_item5's string population, in-domain by construction), then the tool; the helm's condition rides every claim: under `--in-tag` our caller holds TAGS, the native caller real pointers | 2–4 h |
| **S strlcpy bytes** | dst = `cpy d s D L fs fd` | tools/strlcpy_oracle_x86.py (TIE, census, builds) | its 1,008 cases (RESULTS-ORACLE-STRLCPY) | a NEW driver printing dst's Ld cells (the old one stays, so the row 780 run reproduces); `cpy` transcribed with a TIE line | ~1 h |
| **F sum_copy bytes** | pb's cells = `cpyF …` | — | — | **not testable by an output oracle:** in the C, the buffer is a local array clang places on the stack; no driver can read it without changing the program (instrumenting the C) or a debugger reading the frame | **declined**; stated as a LIMIT beside `sumcopy_x86j_out` |

Estimate for M, C, S and W: four tools, four runs (plus one census), **5–9 hours, no Lean**; F declined.

## Recommendation
**M first** (the newest packet; the mirror and the native census exist, and its control is known to red on exactly 2 cases),
then C, then S, then W (it needs its census first). Each arm pinned blind before its one run, in rows 777–780's form: the
population-derived counts and the predictions (including each control's exact disagreement set) committed before any binary
is built.
