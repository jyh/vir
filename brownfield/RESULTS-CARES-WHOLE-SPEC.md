# RESULTS — STATUS-vir row 791: the VALUE of the whole of c-ares `ares_create_query` as a Lean definition (PREDICTIONS-CARES-WHOLE-SPEC, pinned c03e2d0, ADDENDUM 1 1e916e0)

Scored by the 185th vir head on local branch `brownfield-layer`. The order:
1. the pin with its objects (c03e2d0);
2. bf-696, red at cases 10 and 11;
3. ADDENDUM 1 and the regenerated objects (1e916e0), before any other build;
4. bf-696's log (0a02436), then bf-697 and bf-698, logged together (cc29997).

**The whole function's value is now a Lean definition, `Brownfield.CWS.query`.** It covers the return code, `*buflenp`, `*bufp`'s
tag and the buffer, over the writer's existing spec `enc`.
- Its Python mirror agrees with the native verbatim C on 21,908 of 21,908 cases.
- Twelve of those cases, each the native C's own printed row, are checked in Lean by `simp`.
- A one-byte change to one right side reds at exactly that example.

| id | measured | verdict |
|---|---|---|
| WS1 | The spec file equals a fresh regeneration (`cmp` 0), at the pin and again after ADDENDUM 1 (WS1'). | **HOLDS** |
| WS2 | bf-696: `saltbuild EXIT=1`, 2 errors in both orders, `:71:2` and `:75:2`, both "maximum recursion depth", cases 10 and 11. The failure mode the pin NAMED held exactly: only cases 10 and 11, as a recursion limit. | **FALSE as pinned** |
| WS2' | bf-697 (after ADDENDUM 1's `maxRecDepth 200000` on those two examples): `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`, 0 lines containing `error`. | **HOLDS** |
| WS3 | Superseded by ADDENDUM 1 before its build: the mutant carried bf-696's two red cases. | **not run as pinned** |
| WS3' | bf-698: `saltbuild EXIT=1`, exactly ONE error in both orders, `attempts/CaresWholeSpecMut.lean:34:149: error: unsolved goals`, on line 34 (case 1's example), none elsewhere. | **HOLDS** |
| WS4 | 3 logs, not 2. `c03e2d0^..HEAD` lists 1 file, `tools/cares_whole_interp.py`, the pin commit's own `--bound` edit. | **FALSE as worded** |
| WS4' | 3 logs, at the bound of 3. `1e916e0^..HEAD` lists 4 files, all the addendum commit's own edits; `1e916e0..HEAD` lists 0. | **FALSE as worded; the intent HOLDS** |

**3 HOLD, 1 FALSE as pinned (WS2, its named failure mode exact), 2 FALSE as worded (WS4, WS4': a needle defect), 1 superseded.**

## The needle defect, mine
`<commit>^..HEAD` with `--diff-filter=MDR` includes the pinning commit's OWN modifications of files that already existed. That
was the pin's edit of `cares_whole_interp.py`, and the addendum's regeneration of its objects. The form is right only when the
pinning commit adds files and nothing else.

What "nothing edited after the pin" asks is `<commit>..HEAD`, with the commit's own edits listed beside it. For the addendum that
reads 0. A seat card carries the correction.

## What this does and does not establish
- **Established:**
  - `query` computes the native C's result on the 12 examples, by the kernel;
  - the Python mirror computes it on all 21,908 cases;
  - the mirror is a line-for-line transcription of `enc`/`lab`/`encW` plus the header, question, OPT and bound clauses.
- **Not established:**
  - that the Lean `query` equals the mirror on the other 21,896 cases (the tie is the transcription and 12 points);
  - any statement about T's term (that is row 792's value triple).
- **A gap closed on the way:** cares_native's 5,471 names never reach the 255-byte check, so row 788's acceptance of T's term
  never exercised it. On the six boundary names, `cares_whole_interp.py --bound` shows T's term agreeing with the C in all three
  modes (24 of 24 each; the IR mutant 12).
- **Spec-side LIMITS:**
  - Nat fields only (type, class, max_udp_size ≥ 0, as in the population);
  - the allocator's NULL (ENOMEM) is outside it (route H);
  - the opcode is QUERY's 0, as the C sets it.
