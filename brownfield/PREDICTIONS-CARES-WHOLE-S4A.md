# PREDICTIONS-CARES-WHOLE-S4A — STATUS-vir row 792 S4a: the whole's EXACT tail (pinned before its build)

Written 2026-12-06 by the 188th vir head on local branch `brownfield-layer`. **Pinned BEFORE any build of these objects.**

## Why
S4 states the whole against `CWS.query`: the return code, the buffer, `*buflenp` and `*bufp`. Two of the lemmas it would compose
are smoke lemmas, so S4 cannot read the tail through them:
- S3b's `w52`/`w52n` hand BOTH continuations `∀ n_buflen` with no condition. The 255-byte test is stepped, and then dropped.
- S1's `w54` hands its continuation `∀ r gB' gL'`. It forgets retval and both stored cells.

S4a states both blocks exactly. Two design probes came first (commit 1beda68):
- bf-754, probe 12, read the forms:
  - b52's test is `Cmp.ult.ap (signExtend 64 (271#32 + 0#32)) (ofInt 64 (q - 0))`, with buflen := `ofInt 64 (q - 0)`;
  - b54's cells are `update gB (bufp + 0) 1` and `update gL (buflenp + 0) ↑(setWidth 32 buflen).toNat`.
- bf-755, probe 13, proved the tools at the first build: `rdCap0`/`rdCap11` (the test is `decide (271 < q)`, or
  `decide (282 < q)`) and `bl32` (the stored length reads back as q).

## The objects
- **`tools/mk_cares_whole_s1.py --s4a`**, a new mode. Every other mode's output is unchanged (`cmp` 0 each, measured at the
  pin on all 16 files). It reads from T, and refuses anything else:
  - b52's test: `ult (sext 32 64 (addNsw 32 base sel)) buflen`;
  - `base` = 271;
  - `sel` = the select `not[max_udp_size.addr = 0] ? 11 : 0`;
  - buflen = `ofInt 64 (q - 0)`, and both jumps change buflen alone; then → 53, else → 54;
  - b54 stores `*buflenp := toIntU 32 (trunc 32 64 buflen)` and then `*bufp := 1`, and its jump sets retval := 0 alone.
- **`Brownfield/GreenCaresWholeJS4a.lean`** holds:
  - the tools `rdCap0`, `rdCap11` and `bl32`;
  - `w52X` (max_udp_size = 0) and `w52nX` (≠ 0): H53 receives `271 < q` (resp. `282 < q`), and H54 its negation, each with
    buflen = `BitVec.ofInt 64 (q - 0)`;
  - `w54X`: H55 receives retval = 0, `Function.update gB (bufp + 0) 1` and
    `Function.update gL (buflenp + 0) ((setWidth 32 s_buflen).toNat)`.
- **`Brownfield/GreenCaresWholeJS4aRed.lean`** holds three statement mutants:
  - `w52X_flip`: the two branches' conditions exchanged;
  - `w52nX_off`: the OPT case's bound claimed as 281;
  - `w54X_cell0`: `*bufp := 0` claimed.
- The open-collision census reads 0 findings over both files.

## Predictions
| id | prediction |
|---|---|
| WS4A-1 | Both generated files equal a fresh regeneration (`cmp` 0). The other eight modes' 16 files still do. |
| WS4A-2 | bf-756, `PRIO=P2 ./logged-build.sh bf-756 Brownfield.GreenCaresWholeJS4a`, is green: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`. All six theorems print axioms within the standard three. |
| WS4A-3 | bf-757, `PRIO=P2 ./logged-build.sh bf-757 Brownfield.GreenCaresWholeJS4aRed`, ends with `saltbuild EXIT≠0` and exactly 5 errors:<br>• `w52X_flip`: 2, at :23 and :24;<br>• `w52nX_off`: 2, at :34 and :35;<br>• `w54X_cell0`: 1, at :44;<br>• none on any other line, and no timeout. Each mutant differs in a proposition or a cell value, not inside a heap list (RESULTS-CARES-WHOLE-S3C-2D's finding). |
| WS4A-4 | 2 object logs: green at the first build. |
| WS4A-5 | `git diff --name-only --diff-filter=MDR <pin>^..<last object commit>` lists exactly `brownfield/tools/mk_cares_whole_s1.py`. |
