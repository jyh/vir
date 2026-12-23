# PREDICTIONS-CARES-WHOLE-S3C-1 — STATUS-vir row 792 S3c-1: the whole's three loops (pinned before its build)

Written 2026-12-06 by the 187th vir head on local branch `brownfield-layer`. **Pinned BEFORE any build of these objects.**

## Why
After S3a and S3b every shape in the 27 uncovered blocks has a stepper rule (RESULTS-CARES-WHOLE-S3B). What remains is proof:
the three loops first, then the straight-line blocks, then S4.

## The design probe (built before this pin, not a proof)
`attempts/CaresWholeS3cProbe.lean`, bf-713 (`saltbuild EXIT=0`, every goal ends in `sorry`), read the goal forms under
`vrunVW` with w6 = `ofNat 64 i`:
- block 7's test arrives as `hc : Cmp.ult.ap (BitVec.ofNat 64 i) 12#Width.w64.n = true` (or `= false`);
- block 8's `toIntS` evaluates to `.int (BitVec.ofNat 64 i).toInt`, and the store stops there, because omega cannot read
  `.toInt`.
So the loop lemmas take `toIntS` by `mopR` with a counter lemma, as GreenCaresSizeCvJ's `z1` does, and read the test back by
`rdUlt`, in CS.rd63's form.

## The objects
- **`tools/mk_cares_whole_s1.py --s3c1`**, a new mode. Its default, `--s3a` and `--s3b` outputs are unchanged (`cmp` 0 each).
  It reads from T, and refuses anything else:
  - strlen: b1 loads name, with its poison join, and jumps to {2, 4}; b2 jumps to 3; b3 changes `len` alone and returns to 1.
  - Each memset has a zeroing block, a test block whose one `ctr <u K` is at 64 bits, a body storing to `call` once, and an
    increment block changing the counter alone.
  - The header: b6 zeroes `[w6, q]`, b7–b9 exit to b10, K = 12.
  - The OPT record: b47 zeroes `[w6137]`, b48–b50 exit to b51, K = 11.
- **`Brownfield/GreenCaresWholeJS3c1.lean`** holds:
  - the helpers `rdUlt`, `toIntS64N` and `put_rep_snoc`;
  - `l1W`, the strlen loop: `z1` ported to the whole, by strong induction on z − c, exiting to H4 with len = ofInt 64 z;
  - `m7W` and `m48W`, ONE template: by strong induction on K − i, the heap `put call (P ++ replicate i 0) g` with |P| = q and
    room `q + K ≤ Lc`, exiting to H10 / H51 with K zeros;
  - `w6W` and `w47W`, the zeroing blocks, in CPS;
  - `hdr6W` (from b6 with P = [], q = 0) and `opt47W` (from b47 with any P), the composites.
- **`Brownfield/GreenCaresWholeJS3c1Red.lean`** holds three statement mutants:
  - `m7W_K13`: the exit claims 13 zeros;
  - `l1W_z1`: the exit claims len = z + 1;
  - `m7W_room11`: room for 11 bytes, not 12. This is the memory-safety red: the 12th store has no rule.

## Predictions
| id | prediction |
|---|---|
| WS3C1-1 | Both generated files equal a fresh regeneration (`cmp` 0). The S1, S3a and S3b pairs still do. |
| WS3C1-2 | bf-714, `PRIO=P2 ./logged-build.sh bf-714 Brownfield.GreenCaresWholeJS3c1`, is green: `saltbuild EXIT=0`, 0 errors in both orders, 0 `sorry`. All ten theorems (`rdUlt`, `toIntS64N`, `put_rep_snoc`, `l1W`, `m7W`, `m48W`, `w6W`, `w47W`, `hdr6W`, `opt47W`) print axioms within the standard three. |
| WS3C1-3 | bf-715, `PRIO=P2 ./logged-build.sh bf-715 Brownfield.GreenCaresWholeJS3c1Red`, ends with `saltbuild EXIT≠0` and exactly 3 errors, one per mutant: `m7W_K13` at :44 (`exact jWj H10`), `l1W_z1` at :90 (`exact jWj H4`) and `m7W_room11` at :112 (`refine goWj 9`, where the stepper stopped at the store). |
| WS3C1-4 | 2 logs: green at the first build. Priced 2–5. S3 then stands at 6 logs (the probe bf-713 is counted apart). |
| WS3C1-5 | `git diff --name-only --diff-filter=MDR <pin>^..<last object commit>` lists exactly `brownfield/tools/mk_cares_whole_s1.py`. |
