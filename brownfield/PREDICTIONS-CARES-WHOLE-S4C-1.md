# PREDICTIONS-CARES-WHOLE-S4C-1 — STATUS-vir row 792 S4c-1: the whole against CWS.query, max_udp_size = 0 (pinned before its build)

Written 2026-12-06 by the 188th vir head on local branch `brownfield-layer`. **Pinned BEFORE any build of these objects.**

## Why
Every block of the whole is proved (S3c-2d, S4a). S4 states the whole function against `CWS.query`; S4c-1 does it for
max_udp_size = 0, and S4c-2 adds the OPT branch and the final theorem. Three probes came first:
- **Lemma probe 14** (bf-759, commit 8e4535b) proved the spec-side tools: `lc_le`, `encW_len` (|(encW s).1| ≤ |s| + 2),
  `bsR_len` and `enc_dot` (dotW's disjunction makes `enc` of the whole name the writer's `encW` from m).
- **Skeleton probe 15** (bf-760, commit f253acd) checked the composite end to end, with every side condition `sorry`:
  w0W → l1W → w4 → hdr6W → hdrW → dotW → o19W, then Hok → endW → w52X → 53, or w54X → 55. Its explicit positional
  `refine`s unified at the first build, and it traced the three terminal goals.

## The objects (HAND-WRITTEN; no generator change)
- **`Brownfield/GreenCaresWholeJS4c1.lean`**:
  - probe 14's four tools, and `bv0` (a field is 0 as a natural iff it is `0#n`);
  - the spec's buffer: `hdrB` (bytes 0–11), and `heapW` (query's buffer, or the header and `(enc s).1` when the name does not
    encode), with `qbytes_eq` (rfl) and `hdrB_eq` (the header in hdrW's form);
  - `query_fail`, `query_long` and `query_ok`: query's three outcomes;
  - `w55E` and `w53E`: blocks 55 and 53, each with its post given by four equations (v0, heap, *bufp, *buflenp);
  - **`queryW0`**, the composite. Its hypotheses are:
    - z = the NUL's index, `0 ≤ z < 2^31`, `z < Ln`;
    - NoZ before z, and every name byte in 0..255;
    - `max_udp_size = 0#32`;
    - `Lc = z + 18`, the C's own allocation: strlen + 2 + 12 + 4.

    Its post is fixed at the top from `query (bsR name fn z 0) id rd type class udp` (each `.toNat`):
    - the return value is `BitVec.ofInt 32 code`;
    - the heap is `put call (heapW …) gC`;
    - *bufp is `Function.update gB (bufp + 0) tag`, and *buflenp is `Function.update gL (buflenp + 0) length`.

    Its terminals are discharged as follows:
    - **Hfail** (the name does not encode) closes by `w55E`. Code 8 and both cells 0 come from the entry. The heap is the
      header followed by the writer's partial output, which is Hfail's `Out = P`.
    - **53** (the buffer is longer than 271) closes by `w53E`.
    - **54** closes by `w54X` then `w55E`. The cells read `update_idem` (the entry's 0, then 1 and the length), and the
      length is `bl32`.
  - Every argument count in the chain was checked by a script against each lemma's binder list before this pin. That check
    found three of them one short.
- **`Brownfield/GreenCaresWholeJS4c1Red.lean`** was made by a splice script from the green text: `queryW0` whole, with one
  statement change. `queryW0_tag` claims *bufp holds query's tag + 1, a concrete numeral mismatch at every terminal.
- The open-collision census reads 0 findings on both files.

## Predictions
| id | prediction |
|---|---|
| WS4C1-1 | bf-761, `PRIO=P2 ./logged-build.sh bf-761 Brownfield.GreenCaresWholeJS4c1`, is green: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`. All 13 theorems print axioms within the standard three. |
| WS4C1-2 | The red file's build ends with `saltbuild EXIT≠0` and exactly 3 errors, one at each terminal's *bufp bullet: :65 (Hfail), :98 (53) and :110 (54/55). There is no timeout and no error on any other line. If WS4C1-1 fails, the red file is regenerated from the fixed green text and its lines are re-pinned by ADDENDUM before its build. |
| WS4C1-3 | 2–6 object logs. The composite is hand-written; probes measured only its argument counts and the four tools, so the spec equalities (header, buffer, lengths) are unmeasured. |
| WS4C1-4 | No file that existed before the pin is modified: `git diff --name-only --diff-filter=MDR <pin>^..<last object commit>` lists, at most, the two S4c-1 files themselves. |

## Owed beyond this pin
- A closed WITNESS for `queryW0`'s hypotheses (a seat card): one concrete name, region and
  state that satisfies them all, so the theorem is not vacuous. It is due with S4c-2's final theorem.

## ADDENDUM 1 (after bf-762's green, BEFORE any build of the red file)
- **WS4C1-1 failed as pinned.** bf-761 ended with `saltbuild EXIT=1` and exactly 2 errors, both `omega could not prove the
  goal`, at :238 and :247. Those are query_long's and query_ok's length side conditions.
  - `rw [hu0]` also rewrote `s_max_udp_size.toNat` inside `qbytes …`'s own argument, so omega saw `(qbytes … 0).length` and
    `(qbytes … s_max_udp_size.toNat).length` as two atoms.
  - The fix rewrites only the `if`: `rw [if_pos hu0]`, at both sites.
- bf-762 is green: `saltbuild EXIT=0`, 0 errors, 0 `sorry`, 0 timeout lines. All 13 theorems print axioms within the standard
  three.
- The red file was regenerated from the fixed green text by the same splice script. It differs from the pinned red file at
  exactly those two lines (94, 103), and its sites do not move.
- **WS4C1-2' (replaces WS4C1-2):** bf-763, `PRIO=P2 ./logged-build.sh bf-763 Brownfield.GreenCaresWholeJS4c1Red`, ends with
  `saltbuild EXIT≠0` and exactly 3 errors, at :65, :98 and :110. There is no timeout and no error on any other line.
