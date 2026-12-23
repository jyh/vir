# RESULTS-CARES-WHOLE-X86-S3C2B — STATUS-vir row 801, stage S3c-2b (ARM A): blocks 46 and 51 under disclosed budgets; STAGE 3 COVERS EVERY BLOCK

Scored 2026-12-06 by the 191st vir head against PREDICTIONS-CARES-WHOLE-X86-S3C2B as pinned (a8f8ad0). Three logs of record:
bf-825 (green), bf-826 and bf-827 (reds), after five declared probes (bf-820 to bf-824). **All five predictions HOLD.**

## Verdict
- **Every block of the whole of c-ares `ares_create_query` is now in range at stage 3** (`SrcInRange`):
  - `w0F` (S3c-1): the front, b0–b14, in CPS to block 15;
  - `w15R` (S3b): b15–b45, in CPS to block 46;
  - `w46F` (here): block 46 at every state with 0 ≤ q ≤ 2^61, through S3c-2a's `w47F` and `w52R` to the skeleton's exits.
  - The skeleton holds b4, b5, b53, b54 and b55.
- S3d composes these three into the top theorem from the program's entry, then the typed transfer.
- Two declarations carry DISCLOSED budgets at their measured need: `w51R` 800,000 (608,599 measured) and `w46R` 1,000,000
  (802,316 measured). bf-826 shows the budget is load-bearing. Arm B (cuts) removes them without changing a statement; it is
  queued, not dropped.

## The predictions, scored
| id | measured | verdict |
|---|---|---|
| E1 | bf-825 `Brownfield.S2B.SrcWj4`: `saltbuild EXIT=0`, 0 errors (`:L:C:` 0, `^error` 0), 0 `sorry`, module 36 s; w51R, w46R, w46F each on `[propext, Classical.choice, Quot.sound]` | **HOLDS** |
| E2 | 0 timeout lines; exactly 2 `set_option` lines in the file, both `maxHeartbeats` | **HOLDS** |
| E3 | bf-826 `attempts/SrcWj4RedBudget.lean`, after bf-825: `saltbuild EXIT=1`, ONE error, at 15:0 (w51R_nb's docstring line, the declaration's start; a seat card), "(deterministic) timeout … maximum number of heartbeats (200000)" | **HOLDS** |
| E4 | bf-827 `attempts/SrcWj4Red.lean`, after bf-825: `saltbuild EXIT=1`, ONE error (`:L:C:` 1, `^error` 0) at **28:4**, "Application type mismatch" | **HOLDS** |
| E5 | 8 logs: 5 probes and 3 of record | **HOLDS** |

## Limits
- The two budgets are a disclosed exception (a seat card, its measured-exception addendum). Each reading is
  elaboration only, with the kernel skipped. bf-825 built under them with no timeout.
- Arm B is queued: a splitter that walks T's guard and join branches (crc32's refuses them), 4–5 declarations per block,
  bridged by spliced tails.

## ADDENDUM (192nd head, 2026-12-06): the two disclosed budgets are GONE
Row 801 ARM B (RESULTS-CARES-WHOLE-X86-S3C2B-ARMB, 5 of 5 HOLD; pin 93169ce; bf-841 green, bf-842 red as pinned) cut blocks 46
and 51 into pieces under the default budget. SrcWj4.lean has no `set_option`, and w51R, w46R and w46F are byte-identical to
a8f8ad0's. The sentences above that name the budgets, or ARM B as queued, describe the state before that stage.
