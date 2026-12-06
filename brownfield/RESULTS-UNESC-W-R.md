# RESULTS-UNESC-W-R — STATUS-vir row 822: sudo 1.9.5p1's set_cmnd W twin refuted in Lean at the CVE's instance — 7 of 7 HOLD

Scored 2026-12-06 by the 196th vir head on local branch `brownfield-layer`, against PREDICTIONS-UNESC-W-R as pinned at 92905192
(before either build). **The helm's condition (@130,049,419), stated with the result: under `--in-tag` the caller's pointer
array holds TAGS (0 NULL, j the caller's string s_j), not addresses, at x86 too, so the program refuted is not byte-for-byte
sudo's caller.** The heap region `call` rests on heapcap's TRUSTED allocator contract (a fresh region of the size asked).

## The result
`Brownfield.SRW.vu_refuted_W1 : ∀ Q, ¬ Triple (P4 tagsW1 s1W1 s2W1 heapW1 bNW1 b1W1 b2W1 bCW1) (eW e_vu bNW1 b1W1 b2W1 bCW1) Q`:
from four regions holding NewArgv = tags 0,1,0, s1 = `a\` NUL, s2 = `xyz` NUL and a 3-cell heap region, no postcondition is
provable for T's hardened term of sudo 1.9.5p1's set_cmnd W twin (CVE-2021-3156), because its S1 run from a store meeting that
precondition STICKS at the load of s1[3], one past s1's NUL (the walk past the trailing backslash). The same at W2 (s1 = `\`
NUL, then s2), stuck at s1[2]. The precondition is DERIVED from L2's op triples (four allocs and their writes), never asserted.
The fixed release (1.9.5p2) FINISHES from all three stores, and 1.9.5p1 finishes from the no-backslash store.

## Scoring
| id | verdict | evidence |
|---|---|---|
| RW0 | HOLD | A fresh `python3 -I tools/mk_unesc_w_wit.py OUT` at scoring prints both TL files IDENTICAL (805e43873b05, 35efdc326b4e) and `cmp`s 0 against `Brownfield/UnescWWit.lean`, as at the pin. |
| RW1 | HOLD | bf-885 (`Brownfield.RefuteUnescW`, src b976a15cc6bd7a4b): `saltbuild EXIT=0`; 0 errors in both orders; 0 `sorry`. The 12 `#print axioms` lines: `frag_vuW1`, `frag_vuW2` `[propext]`; the other ten `[propext, Classical.choice, Quot.sound]`; no `sorryAx`, no `Lean.ofReduceBool`. The module built in 12 s (the log's own line), the lean process's footprint peaking at 1,218,560 KB (tools/footprint_guard.sh, limit 40 GB, never acted). |
| RW2 | HOLD | `vuW1_v`: `verdict (runIR 4000 …W1…) = (true, false, some (b1W1, 3))`, i.e. stuck at a load of (cap 3, int 3), T's `load index fault p=3 i=3`. `vuW2_v`: `(true, false, some (b1W2, 2))`, (cap 4, int 2), T's cell. Both by `decide +kernel`. Lean's step counts were not measured (only ≤ 4000), as pinned. |
| RW3 | HOLD | `vuW3_v`, `fxW1_v`, `fxW2_v`, `fxW3_v` each `(false, true, none)` by `decide +kernel`: the same instrument returns three distinct verdicts across these runs, so it reads the run. |
| RW4 | HOLD | `preW1`, `preW2`, `vu_refuted_W1`, `vu_refuted_W2` green in bf-885 (RW1's axioms). |
| RW5 | HOLD | bf-886 (audit, `attempts/RefuteUnescWRed.lean`, file_sha256 a5a45cfee7877147 = the pin's): `saltbuild EXIT=1`; exactly 5 errors in both orders (A 5, B 0), each `Tactic \`decide\` proved that the proposition`, at 18:15 (WR1), 23:15 (WR2), 28:2 (WR3), 32:2 (WR4), 35:66 (WR5); 0 `Stack overflow`. |
| RW6 | HOLD | 2 logs (bf-885, bf-886) against the row's bound of 5. `git diff --name-only --diff-filter=MDR 92905192..HEAD` lists 0 files at this commit's parent (this commit adds RESULTS and the two logs only). |

## What this does and does not show
- It shows, in Lean over S1, that T's term of 1.9.5p1's W twin has NO triple at all from the CVE's input: not a weak one, not
  one with an exotic postcondition. With row 821's S2a (16 of 18 blocks equal to D6's) it is the unfixed half of the
  set_cmnd comparison; the fixed half's value theorem is row 823 (PRICE-UNESC-W-0B S1–S4).
- It does NOT show anything about sudo's real caller: NewArgv holds TAGS here (the helm's condition, above), and the heap
  region is the caller's by heapcap's trusted contract. It does not reach x86 (the W terms have not been through ⊢₂ or the
  compiler).
- The instrument's limits: the controls show the verdicts discriminate across these six runs; the reds show the small halves
  (the cell, the run's verdict, the bytes, the base) and the fuel are read. A red that runs a heavy term FALSE was not tried
  (a seat card: such a red aborted twice elsewhere).

## Method notes
- Each heavy run is one TRUE kernel fact about a small `verdict`; `stuckB` is taken from it by a generic lemma over a variable
  state (`stuckB_of_verdict`), never by an elaborator unfolding of the run.
- The four-region store interleaves each alloc with its writes (`regB`), so every write is into the frame's FRONT region and
  no frame is rearranged (the row's READ expected rearrangements; none were needed).
