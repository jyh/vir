# PREDICTIONS — the compiled DEFLATE never runs out of room

Pinned 2026-12-19, off 11f0199f, before any line of the two Lean files named below is written or elaborated.

**Why.** `S4D.deflate_at` (s4/DeflateAt.lean) says that the x86 model reaches the specification's answer, **or leaves the loop with the
out-of-room status RES**, and no proof rules RES out for any input. Addendum 9 of `compiler/DECLARATIONS-DRIVER.md` judged that the
static measure of `s3/S3/ResFree.lean` cannot do it, because the program has recursive calls that push frames, and it priced a proof as "a
value-dependent depth invariant over every mode of stepT". This row tries a smaller proof.

Nothing proved is edited. No file of `compiler/`, `s3/`, `k5/` or `deflate/` changes.

## What was known when this was pinned
**Read in their sources, at the compiler that `k7/` pins (859bce8b):** `S3.res_free`, `top_step` and `resWhy_false`; `K7.drv_iter_DS` and
`deflate_x86_NS`; `K5.reach_inv`; the invariant `tb_rng` in deflate/VIRDeflate/Safety.lean, which is proved: in mode TABLE the byte
counter is 0 to 255 and the bit counter is 0 to 7.

**Measured, by `#eval` on the compiled step, no proof:**
- The program is a main code and a table of four functions. Main makes **one** call into the table. It is in mode TABLE. The code after the
  first test of the mode, which serves every other mode, makes no call into the table.
- `envM` of main is 41 words and `frD` is 1 frame. These are the static measures of `ResFree.lean`.
- The four functions read and write no memory. So a call is a closed run, and its arguments are one of 2,048 pairs (byte, bit).
- All 2,048 runs end with the right bit. They need at most 25 words of ENV and 9 frames; the longest is 184 word steps; all together 254,976.
- Under TABLE's own 5 words and 1 frame that makes 30 words, 240 bytes. The same figure is the most that 20 streams asked for when they
  were run today in the interpreter of `cover_router.py`, with 176 bytes of STACK. They are the streams of `cover_deflate.py demand`.

## The design
Two new files in `k7/K7/`, and a section added at the end of `s4/DeflateAt.lean`.

**`RoomRun.lean`**, generic, names no program. For bounds E (words) and F (frames), a word state is *safe* if every state that a run from it
reaches has at most E words with the growth of its next step, and at most F frames.
1. `safe_step`: a state within the bounds is safe if its successor, when it has one, is safe.
2. `safe_static`: if the code and every pending frame have no call into the table, the measures of `ResFree.lean` bound the run, **for any table**.
3. `runC`: a function with fuel that runs a code that has no memory operation and answers with the returned words if every state on the way is
   within the bounds. `safe_run`: if `runC` answers, the same run above any pending frames is safe, if what comes after it is.

**`DeflateRoom.lean`:**
4. `drv_iter_W`: `drv_iter_DS` with the premise "no state that the word run reaches has a reason for RES" in place of "the table is empty".
5. `bit_runs`: the 2,048 runs, checked by the kernel.
6. `step_safe`: from a store with DEFLATE's invariant, the word run of one step is safe. The mode cell is 0, or it is not. If it is not, the
   rest has no call and 2 closes it. If it is, the two counters are in range by `tb_rng`, 5 and 3 close the call, and 2 closes the rest.
7. `deflate_x86_room`: for every k, the machine reaches the loop head for the k-th time, with its memory related to the k-th store.

## The theorems at the test's addresses
Every premise is `deflate_at`'s, but the two rooms have a floor: er from 328 to 65,520 bytes and sr from 192 to 65,528.

- **`deflate_room`**: for every N there is a step n ≥ N at which the machine is at H, not stopped, and the answer of `VIRDeflate.run` is in
  its memory. There is no other alternative.
- **`never_out`**: at no step is the machine at X, the address that the loop leaves to with any status but DONE.
- **`oneA_room`, `badType_room`**: the two closed instances of `DeflateAt.lean`, without "or RES".

**Not claimed.** Not a number of steps. Not that the answer is in memory between two visits to H. Not that 328 and 192 are the least rooms: 328
is the static bound of 41 words, and those 20 streams needed 240 bytes.

## Predictions
- **NR1.** The two new files and `DeflateAt.lean` elaborate with `saltbuild EXIT=0`; every theorem named above depends on no axiom outside propext,
  Classical.choice and Quot.sound.
- **NR2.** The statements are the ones above: no premise is added, and the floors are 328 and 192.
- **NR3.** The kernel checks the 2,048 runs in one elaboration, in less than five minutes and without an axiom for native code. If not, the
  split into 8 parts by the bit index is the fallback, and NR3 is FALSE.
- **NR4.** No invariant beyond `K5.reach_inv`'s is needed.
- **NR5.** No more than 15 builds to the first green of the last theorem, counted from this pin, the reds not counted. The sketch said 15 to 30.

## Controls
Each is one change to a scratch copy. Predicted is the first declaration that fails.

| id | the change | fails in |
|---|---|---|
| NX1 | the floor of er is 320 | `deflate_room` |
| NX2 | the floor of sr is 184 | `deflate_room` |
| NX3 | the runs may use 8 frames | `bit_runs` |
| NX4 | the runs may use 24 words | `bit_runs` |
| NX5 | the runs are checked for the bit indices 0 to 6 only | `step_safe`, not `bit_runs` |
| NX6 | the check "no call into the table" is asked of main whole, not of the code after the mode test | the lemma that states that check |
| NX7 | `runC` does not test the bounds | `safe_run` |

If a step of the design cannot be proved, that step is the finding, and the results page will name it.

## Addendum 1: a native check at the floors
Pinned 2026-12-19, off 8d35ff07. The theorems above are green at that commit; none of the runs below has been made.

The theorem is about the model. `run.c` gives the program 64 KiB of each room, so no native run has tested the floors. In a copy of `run.c` the
two bounds in the control block become `ENV0 - er` and `RSP0 - sr`, and nothing else changes. The population is all 490 streams (313 and 177), in
both readings: 980 runs for each pair of rooms. A run is compared with the same run at full room in six columns: verdict, length, reason, the
bytes of each room that it wrote, and the sha256 of its output.

- **NR6.** At er = 328 and sr = 192, the theorem's floors: 980 of 980 runs are equal to the runs at full room.
- **NR7.** At er = 240 and sr = 176, what the 20 streams needed: 980 of 980 equal.
- **NR8.** At sr = 168, with er = 328: all 980 leave with the status RES (3), because every stream goes through TABLE, and TABLE has the
  deepest calls.
- **NR9.** At er = 232, with sr = 192: at least one run leaves with RES, and every run that does not is equal to the run at full room.
