# STATUS-vir row 548: D6's safety triple for p2 — results against PREDICTIONS-SUDO-D6-SAFE (11aa951)

Written 2026-12-01 by the 122nd vir head on local branch `brownfield-layer`. The order of commits:
- predictions with the generated term (11aa951);
- the first cut (f4220e0), with dRet and the entry spliced by tools/splice_default.py and tools/splice_entry.py. Each splicer
  first reproduced the earlier hand-spliced text byte for byte (stage 2's mRet, stage 1's eUnescFixed_eq) as its control;
- bf-166 RED and its fixes (0df9189);
- bf-167 GREEN, with the three reds pinned to their lines (5522b0f);
- then the three red runs, bf-168, bf-169 and bf-170, starting 3, 8 and 13 s after 5522b0f.

## The result
`Brownfield.SD.unesc_packed_safe` is **GREEN** (bf-167, `saltbuild EXIT=0`, 0 errors in both orders, on
`[propext, Classical.choice, Quot.sound]`, as is `d1`):

`unesc_packed_safe (ua fr size k : Int) (Lu Lf : Nat) (fu ff : Int → Int)
   (hsz : (BitVec.ofInt 64 size).toNat ≤ Lu)
   (hk : BitVec.ofInt 64 k ≠ 0)
   (hargs : Args fr Lf ff 0 (BitVec.ofInt 64 k).toNat) :
 Triple (RegionAt fr Lf ff ∗ RegionAt ua Lu fu) (eUnescPacked ua size fr k) (PostU fr ua Lf Lu ff)`

**Sudo's unescape loop as fixed in 1.9.5p2, over k arguments packed back to back in one region (D6), is memory-safe at L2 over
T's `--movechk` term.** That holds for every size whose size_t reading fits user_args, every k ≠ 0, and every from holding k zero
bytes at increasing offsets. No run faults. Every stored pointer stays in its region, one past the end included. Every finishing
run leaves from unchanged and user_args holding something. **No sizing equation:** size need not be Σ(len_i + 1). Bytes after the
last argument are allowed, so V2's shape is covered: p2 stays in bounds on it, where p1 writes past user_args.

## Scores
| id | measured | verdict |
|---|---|---|
| SD1 | The claim closes on exactly hsz, hk and hargs (the statement above, from the source at 5522b0f, the pinned claim up to `SU.PostU` written as the opened `PostU`). There is no sizing equation, no bound on size, k, Lf or Lu, and nothing about bytes after the last argument. Axioms `[propext, Classical.choice, Quot.sound]` for `d1` and `unesc_packed_safe`. | **HOLDS** |
| SD2 | **0 library lines:** `git diff 11aa951 5522b0f` over Stepper, StepperV, Green, TLGreen, TLOps, Mop, GreenUnesc1, GreenStrlcpy2, l1/ and l2/ is 0 lines. **0 new op facts:** `bin add 64` and `cmp eq 64` step inside `vrunV`. **ONE new helper**, `args_mono`. My first cut had a second, `dec_toNat`, which the kernel rejected in bf-166 (deep recursion). It was replaced by Stepper's `toNat_dec64` (row 530, the same failure and its fix). Stage 1's `room_lt`, `bv` and `PostU` are reused. **strlcpy's NoZ lemmas are NOT used:** the inner invariant needs only o ≤ z against the current argument's zero, since `*from ≠ 0` at o ≤ z gives o < z. | **HOLDS on the library, op facts and helper bound; FALSE as written on "NoZ lemmas reused"** |
| SD3 | **The structure holds:** the inner loop is d3 at block 3, by strong induction on (z − o).toNat. Its exit is the premise H13 (o ≤ z) into block 13. Block 10 (d10) takes the next trip as premise, with six arrivals: `H10o` four times, `H9` twice. The outer loop is d1 at block 1, by induction on k.addr's value, with ONE conjunct more than stage 1, `j = 0 → 1 ≤ t`, used only at block 17. Path 13 → 15 → 16 → 1 closes the outer trip. There is ONE `by_cases`, at block 17 on t = 1. Blocks 15's and 16's `+ 1 = 0` tests are decided inside `vrunV`. **But block 1's test is NOT an `ite_cases`:** the stepper decides `k.addr = 0` from `hj : ka.toNat = j` in both induction cases. bf-166 showed this: two errors at `ite_cases`'s second `rfl`. So the Booleans USED are four (blocks 3, 5, 10, 13), not five, and `ite_cases` appears 8 times, not 9. | **HOLDS on the shape; FALSE as written on block 1 and both counts** |
| SD4 | **250 lines ≤ 400. 2 proof builds** (bf-166 red, bf-167 green) **plus 3 red runs = 5 ≤ 10**, each `ticket P2` on committed sources in the existing built tree. The point estimate was 300 lines and 6 builds, and it came in under both. | **HOLDS** |
| SD5 | Each red is ONE line (`diff`), committed with its pinned line at 5522b0f before its run (attempts/UNESC-REDS.md). **R6** (`clear hsz` before block 12): **bf-168, ONE error at :133**, the jump after block 12. **R7** (`clear h1` in d17): **bf-169, ONE error at :105**, the t ≠ 1 arm's jump; the t = 1 arm closes. **R8** (`clear hzL` in place of the `have hoL`): **bf-170, ONE error at :155**, the `ite_cases` after block 3. 0 errors in any other declaration. **LIMITS:** (a) as stage 1's R1/R3, no stuck goal is printed; each error is the next step's first `rfl` meeting no jump or ite, so the stopping access is a difference argument. (b) SD5 worded R7's stop as "block 17's store at t − 1". The term's t ≠ 1 arm loads to's movechk probe at t − 2 BEFORE that store, so by reading the term the first unprovable access is the probe. The pin (after the green, before the run) said so. (c) R8's semantic form is `clear hzL`, not stage 1's `skip`: o ≤ z and z < Lf are both in scope here. | **HOLDS at the pinned lines; R7 FALSE as worded on which access (read from the term)** |
| SD6 | T at a41be8e (`git show a41be8e:brownfield/tools/llvm2s1.py`, run from scratch) regenerates TL_unesc_packed_fixed_mc.lean: `cmp` EQUAL. Control: one byte appended reads DIFFER. | **HOLDS** |

## The row so far, whole
- **One file, 250 lines, 5 builds** (2 proof, 3 reds). SURVEY-SUDO-D6 priced safety at 250–400 lines.
- **Predictions:** 6 pinned. SD1, SD4 and SD6 HOLD. SD2, SD3 and SD5 HOLD on their main claims and are FALSE as written on one detail
  each: NoZ unused; block 1 decided by the stepper (8 and 4, not 9 and 5); R7's first access is the probe.
- **SLIPS, all mine:**
  - `dec_toNat` repeated row 530's kernel failure, whose fix (`toNat_dec64`) was already in Stepper. I wrote the lemma before
    searching the library for it. A `simp only` runs the default simprocs, which reduce 2^64 before omega.
  - To probe that failure I wrote attempts/DecProbe.lean, which ALREADY EXISTED (row 530's bf-099 probe, tracked). The write
    replaced it on disk. `git status` showed `M`, and it was restored by `git checkout` before any commit; no commit ever carried
    the overwrite. That probe's text is what pointed to `toNat_dec64`. The red-writer for this row opens with `'x'` (refuse an
    existing file).
  - SD3 predicted an `ite_cases` at block 1 although my own card covers it: an induction on the tested
    slot's VALUE puts a deciding fact in scope at every case.
  - The pinned names R6–R8 clash with stage 3's R6–R8 in attempts/UNESC-REDS.md. They are kept as pinned and qualified there.
- bf-166's log carried one home path (the failed build's LEAN_PATH trace). It was redacted before its commit, and the commit
  was gated on a zero count.

## What this does NOT claim
- That T is correct. The proof is about TL_unesc_packed_fixed_mc as printed.
- Anything about the VALUE (the joined unescapes): PostU says only that user_args holds something. That is row 548's next stage.
- Anything about p1 on D6. Its reds by TLRefute's route are owed, with two-argument witnesses holding bytes after the last argument.
- The upstream outer loop. D6 replaces sudo's argv walk (`from = *av`, G1) with offsets in one region. A bug in how av is walked
  cannot be seen here.
- Overlapping buffers: the separating `∗` covers non-overlapping from and user_args only.

**What would show this file wrong:** a figure that does not re-drive from the logs and shas named; a red that is not its one-line
`diff`; a statement that differs from the source at 5522b0f.
