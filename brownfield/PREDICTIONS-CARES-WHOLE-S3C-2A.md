# PREDICTIONS-CARES-WHOLE-S3C-2A — STATUS-vir row 792 S3c-2a: the header blocks with an EXACT heap (pinned before its build)

Written 2026-12-06 by the 187th vir head on local branch `brownfield-layer`. **Pinned BEFORE any build of these objects.**

## Why
S4's `query` reads the buffer's bytes and both cells, so the straight-line blocks need EXACT heaps, not S1's `∀ gC'` skeleton.
The stepper leaves a chain of `Function.update`s over the memset's `put` heap. The design probes measured how to fold it back:
- bf-719, probe 4: b10's two QID stores in the stepper's forms, and its stop at byte 2's poison join.
- bf-720, then bf-721, the lemma probe: `put_set_q`, `put_get_q`, `qid_lo` and `qid_hi` are proved. bf-720 failed first because
  omega cannot read `&&& 255`.
- bf-722 and bf-723: spent. An attempts file is not importable, and a name was out of scope.
- bf-724: simp reduced `0 + 0` before it reached the update, so the lemma's `ua + (q + k)` never matched.
- bf-725: restated over one offset `ua + j`, the fold turns b10's two stores into `put call [hi, lo, 0, …] g`, and the stepper
  then runs through the byte-2 read, the OR and its store, to b10's `ite` on rd.

## The objects
- **`tools/mk_cares_whole_s1.py --s3c2a`**, a new mode. Every other mode's output is unchanged (`cmp` 0 each). It reads from
  T, and refuses anything else: b10 → {11, 12}, b11 and b12 → 13, b13 → {14, 15}, b14 → 15, and no jump changes a slot.
- **`Brownfield/GreenCaresWholeJS3c2a.lean`** holds:
  - `put_set_j`, `put_set_jI` (an Int value), `put_get_j`, `qid_lo` and `qid_hi`;
  - `vfoldP`, a `simp only` with omega or simp as its discharger, and `vrunVWSP`, which alternates `vrunVWS` and `vfoldP`;
  - `hdrW`: from b10 with the literal 12 zeros at q = 0 to b15, by four `ite_cases` leaves (rd × max_udp_size). The
    continuation H15 holds `put call [id/256%256, id%256, b2, 0, 0, 1, 0, 0, 0, 0, 0, b11] g`, with b2 and b11 named by their
    spec: `if rd = 0 then 0 else 1` and `if max_udp_size = 0 then 0 else 1`.
- **`Brownfield/GreenCaresWholeJS3c2aRed.lean`** holds two statement mutants of `hdrW`: `hdrW_rd` (the RD byte inverted) and
  `hdrW_qid` (the QID bytes swapped).

## Predictions
| id | prediction |
|---|---|
| WS3C2A-1 | Both generated files equal a fresh regeneration (`cmp` 0). The S1, S3a, S3b and S3c-1 pairs still do. |
| WS3C2A-2 | bf-726, `PRIO=P2 ./logged-build.sh bf-726 Brownfield.GreenCaresWholeJS3c2a`, is green: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`. All six theorems print axioms within the standard three. |
| WS3C2A-3 | bf-727, `PRIO=P2 ./logged-build.sh bf-727 Brownfield.GreenCaresWholeJS3c2aRed`, ends with `saltbuild EXIT≠0`:<br>• `hdrW_rd`: exactly 4 errors, one at each leaf's `exact` line (:33, :36, :45, :48), each the closed byte against the inverted claim;<br>• `hdrW_qid`: at least 4 errors, every one at a leaf's `exact` line (:67, :70, :79, :82);<br>• no error on any other line. |
| WS3C2A-4 | 2 object logs: green at the first build. Priced 2–6, since this is the first exact-heap block. |
| WS3C2A-5 | `git diff --name-only --diff-filter=MDR <pin>^..<last object commit>` lists exactly `brownfield/tools/mk_cares_whole_s1.py`. |

## ADDENDUM 1 (after bf-738's green, BEFORE any build of the red file)
- WS3C2A-2 failed as pinned. bf-726 to bf-737 were red, and the fixes, all in the generator, were:
  - `import Brownfield.S2B.StepS` (bf-726);
  - a byte bound for a stored byte read back (`byte8_le`/`byte8_le8`, `WPair.lo`/`WPair.hi`/`Width.n` in the discharge, and
    `exact byte8_le8 _` after it, because the cast does not match syntactically);
  - H15 now names b0 and b1 by equations, discharged by `qid_hi _` and `qid_lo _` under `exact`. The stepped term's implicit
    source width is not syntactically the lemma's 16, so `simp only [qid_hi, qid_lo]` made no progress (bf-737).
  - Probes bf-730, bf-731 (probe 6), bf-733 (probe 7), bf-735 (probe 8) and bf-736 (probe 9) located each stop.
- bf-738 is green.
- The red file's leaf lines moved with the template. **WS3C2A-3' (replaces WS3C2A-3):** bf-739,
  `PRIO=P2 ./logged-build.sh bf-739 Brownfield.GreenCaresWholeJS3c2aRed`, ends with `saltbuild EXIT≠0`:
  - `hdrW_rd`: exactly 4 errors, one at each leaf's `exact` line (:32, :34, :42, :44);
  - `hdrW_qid`: at least 4 errors, every one on a leaf's `exact` line (:62, :64, :72, :74);
  - no error on any other line.
