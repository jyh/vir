# STATUS-vir row 738: the HARDENED c-ares writers — a PRICE (no Lean)

Written 2026-12-05 by the 174th vir head on local branch `brownfield-layer`, after rows 735 (the hardened count, RESULTS-HARDENED-
KJ-0..5, 27/27, 13 logs) and 737 (`--movechk-formed`, RESULTS-T-MOVEFORM). Nothing here is a prediction.

## Measured (scratch prints; every figure re-derives from the commands named)
- **The intake.** T at each writer's recorded command (PREDICTIONS-CARES-ENCODE{,-FIXED}-CV0: `--layer --no-default --movechk
  --cap-var`) reprints the committed TL file byte for byte (`cmp` 0, both writers). The hardened print adds `--poison-join
  --movechk-formed`; against the plain print (names normalised) ONE line differs (the dispatcher body), as for the count.
  `--movechk-formed` changes neither writer's term (RESULTS-T-MOVEFORM MF4).
- **Fourteen poison statements per writer, not one per load.** tools/poison_census.py on each hardened print: 37 loads = 23 plain
  + 14 faulting loads at −1; 14 statements, one in each of blocks 0, 1, 4, 5, 8, 9, 11, 12, 19, 20, 22, 23, 25, 27 (the two
  writers' censuses are identical). The other 9 loads (blocks 2, 13, 15, 18, 24, 25, 26, 29, 31) are movechk probes (offset
  `(o + 1) − 1`) and take none, as the count's two did.
- **Every guarded read is of the NAME.** All 14 `load i8` in each writer's IR read through `name.addr` or `p`, and T's
  `ptr_slots` map `p` to `name`; the output region (`q0`, slot `q`) is only stored. So the byte premise is the count's `hbyte` over
  the name's region; the output region needs none.
- **The read offsets** (the stepper's simp-normal forms matter, RESULTS-HARDENED-KJ-0's bf-495): block 0 at `0 + 0` (expect `fn
  name`), block 1 at `name.addr`'s offset + 1, blocks 4, 5 at `name.addr`'s offset, blocks 8, 9, 11, 19, 20, 22, 25, 27 at `p`,
  blocks 12, 23 at `p + 1`.
- **The plain chains** (tools/s2b_stage_census.py): cares_fix (the fixed writer) 12 logs (0a 1, 0b 4, 1 1, 2 2, 3 2, 4 2);
  cares_enc (1.11.0's writer) 19 logs (0a 1, 0b 2, 1 1, 2 2, 3 1, 4 12). Value proofs: GreenCaresFixedCv.lean 298 lines (37 `vrunV`,
  20 theorems; generated from GreenCaresSafe), GreenCaresEncCv.lean 62 lines (generated from GreenCaresP1, no stepper call of its
  own). In-range proofs: SrcEv and SrcFv, 466 lines and 33 `vrunRSN` each.

## The route (the count's, per writer; the fixed writer first, its value proof is where the steps are)
1. **Stage 0a + 0b:** T's print; the probe and value file by asserted renames (tools/mk_cares_count_cvj.py's form); `vrunVJ` for
   `vrunV` (37 sites); `hbyte` on every block lemma that reads and on the claim; the byte fact at each of the 14 reads in the
   stepper's simp-normal form. The diagnostic that settles a form costs one log (bf-495's way) and is worth taking early.
2. **Stages 1–4a:** renames by the count's tools (s12, s3 with `vrunRSNJ` for 33 `vrunRSN`, s4); the claims gain `hbyte` only.
3. **The 1.11.0 writer** after the fixed one: its value file re-targets GreenCaresP1, so read what it steps before pinning.
4. **Witnesses and main sides** go to row 739 (the versions composition already grounds both writers at "a" on one store).

## The price
- Fixed writer, stages 0a–4a: the count took 9 logs for the same stages (one a diagnostic); its 0b had 5 reads in 3 lemmas, this
  one has 14 reads over a 298-line proof. **9–14 logs.**
- 1.11.0 writer, stages 0a–4a: **6–10 logs** (smaller value file; stages 1–4a by the same tools).
- **Both: 15–24 logs at P2,** reds included. The risk, named: a read inside a loop lemma whose bound on `p` is not in context where
  the stepper reaches it (the count had them all; a writer's 33-block loop may not), which turns a one-line fact into a lemma
  argument per site; if so, the fixed writer's band widens to 14–20.
