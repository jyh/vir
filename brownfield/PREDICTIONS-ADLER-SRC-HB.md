# PREDICTIONS — STATUS-vir row 589: a heartbeat profile of SrcAv (adler32_z's SrcInRange), its DO16 parts measured

Pinned 2026-12-02 by the 133rd vir head on local branch `brownfield-layer`, BEFORE any build of the audit file below.
RESULTS-ADLER-SRC's AR5 held as a pass/fail (bf-296 green, no limit raised), but its per-part cost, "about 98,000 plus its
bridge's one `simp only`", was a DERIVATION from bf-295's rate: tools/hb_profile.py could not read a file with macros and
`include`. This row measures it. The results land as an addendum to RESULTS-ADLER-SRC.

## The instrument (committed with this pin)
- **tools/hb_profile.py, edited BEFORE this pin:**
  - the split now accepts `macro`, `macro_rules`, `syntax`, `include` and `omit` items;
  - `include`/`omit` items are COPIED, like `section`/`variable`/`end`. Without SrcAv's `include hb hLb`, a copy's proof could
    not name hb;
  - `macro`/`syntax`/`macro_rules` items are NOT copied. A non-local one is global once its module is imported, and a copy
    would declare a second parser for the same token;
  - a module in a subdirectory (`S2B/SrcAv`) is imported with dots.
- **Measured before this pin (tool controls, no build):**
  - RED on HEAD's tool (blob 4d06330e): `hb_profile.py SRCA … S2B/SrcAv --skip-kernel` refused, rc 2, "unknown top-level shape
    'macro "vstepRSA" …'", and wrote nothing;
  - the edited tool regenerates the three earlier profiles BYTE-IDENTICAL (cmp, and sha256/16 equal): attempts/AdlerCvHb.lean
    (AV, `--skip-kernel`, 45150c8c9b39425e), attempts/AdlerMcHb2.lean (MC, 2153338bb4bad9b3) and attempts/AdlerMcHb3.lean (MC,
    `--skip-kernel`, 793ca177686c6b4c). The copies were written under attempts/ and deleted;
  - **attempts/SrcAvHb.lean** (its output, `SRCA … S2B/SrcAv --skip-kernel`): 47 declarations, 467 lines. That equals the 47
    `theorem` lines of Brownfield/S2B/SrcAv.lean (`grep -cE '^(theorem|example) '`). The file carries `section`, `variable`,
    `include hb hLb` and `end`, and no macro. Its header still names "row 588 stage 0b" (the generator's fixed text, kept so
    the regenerations stay identical).
- The audit runs under `debug.skipKernelTC` (attempts/ only, unsound by design), so each reading is the ELABORATION alone,
  which is what `maxHeartbeats` bounds. Readings are in units of 1000 heartbeats, as `maxHeartbeats` (200000) is.

## The rate this derives from (bf-293 and bf-295, skip-kernel, read from their logs by script)
- Whole DO16 walks (bf-293): block 18 392,541; block 24 395,378. That is 4,089 and 4,076 per binding over 96 and 97.
- Block 18's prefixes (bf-295, entry `goR` included): 18 bindings 77,337 (4,296.5 each), 36 bindings 147,540 (4,098), 48
  bindings 192,188 (4,004). The marginal rate falls slightly: 3,900 per binding over 18–36 and 3,721 over 36–48.
- A part walks 24 bindings (z24: 25): 22 `vstepRSN` and 2 `srcR_mopA` (z24 has one more, binding 0's `len − 16`). By the
  rate, that is 89,296 (24 at the 36–48 marginal) to 103,116 (24 at the 18-prefix average) before its bridge. The bridged parts add one `simp only … at h` over the next part's statement.
  The last parts (z18p3, z24p3) have no bridge; they walk to the jump with `vrunRSN`, then `jR` and one `omega`.

## Predictions
| id | prediction |
|---|---|
| HB1 | **The audit builds: `saltbuild EXIT=0`, 0 errors in both orders, exactly 47 readings, and tools/hb_table.py reads the log without refusing.** A copy that fails to elaborate in `Brownfield.SRCA.HB` is a red of the INSTRUMENT, not of SrcAv. |
| HB2 | **Control: every reading is below 200,000.** bf-296 built SrcAv green at the default limit, so an elaboration reading at or over it means the instrument is not measuring what the limit bounds. |
| HB3 | **Each of the eight DO16 parts (z18, z18p1, z18p2, z18p3, z24, z24p1, z24p2, z24p3) reads between 80,000 and 160,000.** This is AR5's derivation, made a band: about 98,000 for the walk, plus a bridge I have not measured. |
| HB4 | **Each block's four parts sum to between 0.95× and 1.50× its whole walk** (block 18: 392,541; block 24: 395,378). The parts walk the same bindings as the whole. They add three initial unfolds, three bridges and six `srcR_mopA` erasures, and bf-294 measured the erasure as dearer per binding than vstepRSN. |
| HB5 | **A bridge's cost grows with the tail it normalises, so the bridged parts fall in order: z18 > z18p1 > z18p2 and z24 > z24p1 > z24p2.** Their bridges `simp only … at h` over 72, 48 and 24 remaining bindings, and their initial unfolds go over 96, 72 and 48. This is a MODEL of the bridge (the walk's own remaining-text model was refuted at bf-295), and it may fail. |
| HB6 | **The eight DO16 parts are the eight largest readings in the file:** every other declaration reads below the smallest part. |
| HB7 | **The eight parts are at least half the file's total.** |
| HB8 | **Budget and edits:** 1 build at `ticket P2`, at most 3. A red is read at its site before any change. A tool fix is re-pinned by an addendum here before the next build. After this pin, `git diff --name-only --diff-filter=MDR <this pin>..HEAD` lists 0 files, except this file's addenda and RESULTS-ADLER-SRC (the addendum). |

## What would show this file wrong
- the audit failing on SrcAv's own proofs, when they build green as written;
- a reading at or over 200,000;
- a part outside its band, which would mean the linear rate does not carry across a cut;
- this file edited after the build, except by a dated addendum.
