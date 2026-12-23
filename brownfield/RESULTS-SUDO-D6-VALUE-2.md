# STATUS-vir row 548, D6 value stage DV2: results against PREDICTIONS-SUDO-D6-VALUE-2 (ca0036d)

Written 2026-12-01 by the 123rd vir head on local branch `brownfield-layer`. The order of commits:
- predictions (ca0036d, the 122nd head);
- the first cut (0fb5a22);
- bf-174 GREEN at its first build (befbf6c);
- the two reds pinned to their lines (24e6bc6);
- bf-175 and bf-176 (4e9d283).

## The result
`Brownfield.SD.unesc_packed_value` is **GREEN at the first build** (bf-174, `saltbuild EXIT=0`, 0 errors in both orders, no
`sorry`, `[propext, Classical.choice, Quot.sound]`). **This is THE VALUE of D6**: sudo's fixed unescape loop over k ≠ 0 arguments
packed back to back in one from region, over T's unmodified `--movechk` term. Let zs be the argument ends (successive least
zeros), S each argument's unescape followed by one space, and D size's size_t reading. Then:
- **|S| ≤ D:** the result is user_args itself, and user_args holds S with its last byte (the last space) overwritten by NUL, then
  fu beyond.
- **D < |S|:** the result is NULL, and user_args holds S's first D bytes, then fu.

from is unchanged in both. There is no sizing equation.

## Scores
| id | measured | verdict |
|---|---|---|
| DX1 | The claim, as pinned up to binder names, closes on exactly `hsz`, `hk` (k's reading = \|zs\|), `hne` (zs ≠ []) and `hseg`. It uses the three axioms (bf-174 :202). | **HOLDS** |
| DX2 | The outer loop `d1V` is at block 1, by induction on j = k.addr's value. Its invariant is `P ++ joinS o zs = S`, \|zs\| = j, `Seg o zs`, \|P\| = t, 0 ≤ t ≤ D, and j = 0 → 1 ≤ t. **One conjunct was added that DX2 does not list: safety's `0 ≤ o`**, which d3V's `hs0` needs. Neither falsifier occurred: there is no other split, and block 1 has no `ite_cases` (the file has exactly one, at block 13). The succ case enters d3V with s := o and R := `32 :: joinS (z + 1) zs'`. H11d is discharged by `nullV` at n = 11, the same lemma block 13's NULL uses at n = 14. H13 goes through `d13V` into the next trip (`ih`). | **HOLDS** (one conjunct disclosed) |
| DX3 | **Two new lemmas beyond the definitions and the block lemmas: `put_last` and `nullV`.** The NULL lemma's list fact (\|S\| > D and S.take D = P) is proved INSIDE nullV (`hlt`, `htk`), not as a separate lemma. The block lemmas are d18F/d18T (block 18 in V2's u14F/u14T shapes), d11V, d14V, d13V, d17V, d1V and d0V. **0 library lines:** `git diff ca0036d 4e9d283` over GreenUnesc1, GreenUnescV1, GreenUnescV2, GreenUnescD6, GreenUnescD6V1, Stepper and StepperV is empty. DV1's d3V, V1's put/put_snoc/put_nil and V2's vT/vF are reused by import. | **HOLDS** |
| DX4 | **202 lines ≤ 320. 3 builds ≤ 8** (1 proof, 2 reds). Each is `ticket P2` on committed sources: bf-174 at 0fb5a22, and bf-175 and bf-176 at 24e6bc6. | **HOLDS** |
| DX5 | **A** (hOfP's success arm made `put ua S fu`, :34): bf-175 gives **ONE error at :145**, as pinned (d1V's zero case, `exact jD (d17V …)`). **B** (vOfP's split moved to \|S\| < D, :32): bf-176 gives **TWO errors, at :86 and :145**, as pinned. :145 is semantic: at \|S\| = D the term returns user_args. :86 is a naming red: nullV's `if_neg` names `≤`, and the NULL arm itself stays true. Each run reads `saltbuild EXIT=1`. | **HOLDS** |

**DV2 whole: 5 of 5 predictions HOLD**, with one file of 202 lines and 3 builds. The proof was green at the first build.

## Readings taken where the predictions' wording left a choice (each disclosed, none changes a verdict)
- **DX5 (a)** says "put_last's use replaced by the unoverwritten `put ua S fu`". The one-line form taken is the SPEC mutant, on
  hOfP's success arm (as V2's R13 was). Mutating d17V's own statement would need two lines.
- **DX5 (b)** says "the claim's split moved to \|S\| < D". The one-line form taken moves vOfP's split, the result's split, and
  leaves hOfP's. Moving both splits would be two lines (V2's R14 moved three).
- **DX2's** invariant list omits `0 ≤ o`; it is carried as in safety's d1.

## Conduct
- bf-175 and bf-176 ended within seconds, before their job registry row was written, so no row exists for them. bf-174 was
  registered at fire and marked ended rc=0.
- bf-176's log carried the harness `setpgid` line with a home path. It was redacted to `~/fleet` before its commit, with the gate
  in the same command (0 hits).

## What DV2 does NOT claim
- That `Seg` is satisfiable for every from: the claim is about every from region that has such a zs. Row 549's interpreter check
  was for the single-argument value (row 546), not for D6.
- That T is correct: the proof is about TL_unesc_packed_fixed_mc as printed.

**What would show this file wrong:** a figure that does not re-drive from bf-174..176 and the shas named, or a red that is not its
one-line `diff`.
