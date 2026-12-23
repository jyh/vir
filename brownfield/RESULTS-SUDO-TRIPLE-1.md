# STATUS-vir row 543 stage 1: the FIX's safety triple — results against PREDICTIONS-SUDO-TRIPLE-1 (3784f6a)

Written 2026-12-01 by the 120th vir head on local branch `brownfield-layer`. The order of commits:
- the predictions with the generated term (3784f6a);
- the first cut (b4f5466);
- bf-148 RED and its fixes (20ee2cd);
- bf-149 GREEN, with the three reds pinned to their lines (48db3b9);
- then the three red runs: bf-150, bf-151 and bf-152, starting 4, 8 and 12 s after 48db3b9.

## The result
`Brownfield.SU.unesc_fixed_safe` is **GREEN** (bf-149, `saltbuild EXIT=0`, 0 errors in both orders, on
`[propext, Classical.choice, Quot.sound]`):

`unesc_fixed_safe (ua fr size : Int) (Lu Lf : Nat) (fu ff : Int → Int)
   (hsz : (BitVec.ofInt 64 size).toNat ≤ Lu)
   (hnul : ∃ k : Int, 0 ≤ k ∧ k < (Lf : Int) ∧ BitVec.ofInt 8 (ff (fr + k)) = 0) :
 Triple (RegionAt fr Lf ff ∗ RegionAt ua Lu fu) (eUnescFixed ua size fr) (PostU fr ua Lf Lu ff)`

**Sudo's unescape loop as fixed in 1.9.5p2 (CVE-2021-3156), narrowed to one argument, is memory-safe at L2 over T's `--movechk`
term for EVERY size whose size_t reading fits user_args and EVERY NUL-terminated from.** No run faults. Every stored pointer
stays in its region, one past the end included. Every finishing run (NULL or not) leaves from unchanged and user_args holding
something. **No sizing equation:** size need not be strlen(from) + 1. The room checks bound the writes; `from[1] != '\0'` bounds
the reads.

## Scores
| id | measured | verdict |
|---|---|---|
| SU1 | The claim closes on exactly hsz and hnul (the statement above, from the source at 48db3b9, identical to the pinned draft). There is no sizing equation, no `size < 2^64` and no bound on Lf or Lu. Axioms: `[propext, Classical.choice, Quot.sound]`, for both `u1` and `unesc_fixed_safe`. | **HOLDS** |
| SU2 | **0 library lines changed:** `git diff 3784f6a 48db3b9` over Stepper, StepperV, Green, TLGreen, TLOps, Mop, l1/ and l2/ is empty. **0 new op facts:** `bin sub 64`, `cmp ult 64`, `zext 8→32` and `ofInt 64` all stepped by `mopR rfl rfl` inside `vrunV`. **ONE helper lemma:** `room_lt`, the room check read unsigned. It gives t < D from `ult (D − ofInt 64 (t − 0)) 1 = false` and 0 ≤ t ≤ D. | **HOLDS** |
| SU3 | **The structure holds.** u8 (block 8) takes the next trip's triple as its premise H1. Six arrivals reach it: `H8o` four times (block 2 false, block 3 false, block 4 true, block 6 true) and `H7` twice (blocks 5 and 6 false, through block 7). The loop is u1, by strong induction on (k0 − o).toNat. Block 13 splits on t = 0 before stepping. **The tests the proof must KNOW are exactly the four predicted:** block 1 (`*from`), block 3 (`from[1] != 0`), and blocks 8 and 11 (the room checks). **But the file uses `ite_cases` 8 times, not 4.** Blocks 2, 4, 5 and 6 use it with the Boolean discarded (`fun _ =>`) as a both-arms device, where `ite_both` would also serve. | **HOLDS on the known tests and the shape; FALSE as written on the count of `ite_cases` uses (8)** |
| SU4 | **220 lines ≤ 420. 2 proof builds** (bf-148 red, bf-149 green) **plus 3 red runs = 5 ≤ 13**, each `ticket P2` on committed sources. The point estimate was ~280 lines and 8 builds, and it came in under both. | **HOLDS** |
| SU5 | Each red is ONE line (`diff`), committed with its predicted lines at 48db3b9 before its run (attempts/UNESC-REDS.md). **R1** (`clear hsz` before block 10): **bf-150 RED, ONE error at :122**, the jump after block 10. `vrunV` stopped before the jump: block 10's first user_args access is to's probe, and only hsz links D to Lu. **R2** (hb1 not derived): **bf-151 RED, TWO errors at :163 and :165**, each `Unknown identifier hb1`. As pinned, this is a NAMING red: the skip path's discharge names the term's `from[1] != 0` Boolean. The NEED is stage 3's refutation of m1 on W1. **R3** (hoL not derived): **bf-152 RED, ONE error at :141**, the `ite_cases` after block 1. `vrunV` stopped at the load of `*from`. 0 errors in any other declaration. **LIMIT:** R1 and R3 print no stuck goal, only that the next `rfl` met no matching shape, so the stopping step is a difference argument (as row 537's SB5). | **HOLDS** |
| SU6 | T at a41be8e (`git show a41be8e:…/llvm2s1.py`) regenerates TL_unesc_fixed_mc.lean byte for byte (`cmp` equal). | **HOLDS** |

## Stage 1, whole
- **One file, 220 lines, 5 builds** (2 proof, 3 reds). The price note gave 260–420 lines and 7–13 builds for stage 1, so the stage
  came in under.
- **Predictions:** 6 pinned. 5 HOLD. SU3 holds on the known tests and the shape, and is FALSE as written on one count.
- **SLIPS, all mine:**
  - bf-148 had 7 errors: two hand-copied terms with paren slips (uRet and the entry; both are now taken mechanically from the
    generated file); an `rfl` after a closed goal; and u0 handing the loop the entry's r and fl, where block 0 passes T's
    placeholders 0 and false.
  - My first error count on bf-148 used one needle order and read 0. Lean prints `error: file:line:col` here. From then on every
    count used both orders (the fleet map's false-zero rule 9).
  - bf-148's log was first committed with ONE unredacted home path (the toolchain's) at 142c752. It was amended to 20ee2cd within
    a minute, on the local branch only, and never pushed. The other paths in that log had been redacted.

## What this does NOT claim
- That T is correct. The proof is about TL_unesc_fixed_mc as printed. evidence's READ-542 found that T's interpreter and this
  Lean text agree with native ASan on the four witnesses (32/32).
- Anything about the VALUE: PostU says user_args holds something. That it holds from's unescaped bytes is not stated.
- Anything about the vulnerable file p1 or the mutants m1 and m2. Those are stages 2 and 3.
- Anything outside the narrowed loop. The full argv object (pointer-holding memory, libc calls) and sudo's MODE_RUN half of the fix
  are recorded in SURVEY-SUDO and not taken.
- Overlapping buffers: the separating `∗` covers non-overlapping from and user_args only, as the C caller's contract has it.

**What would show this file wrong:** a figure that does not re-drive from the logs and shas named; a red that is not the one-line
change `diff` shows; a statement that differs from the source at 48db3b9.
