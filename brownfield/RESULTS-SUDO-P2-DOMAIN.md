# RESULTS-SUDO-P2-DOMAIN: where the fixed loop of sudo 1.9.5p2 is safe, exactly (row 1066)

Scored 2026-12-21 by the 321st vir head, on local branch `brownfield-p1dom`, against PREDICTIONS-SUDO-P2-DOMAIN (committed with the tool before its first run). No Lean was run: a census and a price, no theorem. The run is `logs/sudo1066-p2-domain.log`, 6 seconds, by `tools/sudo_p2_domain.py`, the first run of it.

**In one sentence:** with a `size` that is at most the cells of `user_args` and k ≥ 1, the fixed loop is safe if and only if `from` holds its k arguments, or the room runs out before `from` does; in the second case it returns NULL.

So the fix does what it is for: with the k arguments there, nothing in them can make it read or write behind a buffer. What it still asks of its caller is what the C cannot check: that the k NULs are there, and that `size` is the truth.

## The claim, in full
`p2Out` is one pass over the cells of `from` (the table is in the predictions page): the bytes written, N of them, and whether the k arguments come to their end ("done"). With Lu the cells of `user_args`:
- safe if and only if it is done and N ≤ Lu, or `size` < N and `size` ≤ Lu;
- then it returns `user_args` with the text, its last byte made a NUL, if it is done and N ≤ `size`; else NULL, with the first `size` bytes of the text in the buffer.

## Scores (65,535 cases)
| id | verdict | measured |
|---|---|---|
| SY1 | **HOLDS** | 0 differ from a loop written from the C: the answer, the cells, the buffer that is overrun first and where |
| SY2 | **HOLDS** | 0 differ in the native C at -O0 between two guard pages |
| SY3 | **HOLDS** | 0 differ in T's term on 59,613; the other 5,922 have an empty buffer, which no store has. Each fault is a refused load of the first cell behind a buffer |
| SY4 | **HOLDS** | "done" is "`from` holds at least k NULs" on every case |
| SY5 | **HOLDS** | `size` = Lu: with the k arguments there 0 of 12,364 fault; with fewer NULs 4,896 fault and 5,571 return NULL |
| SY6 | **HOLDS** | `size` = Lu: the old loop is safe on 6,853, and the fixed one on each of them. They return the same on 6,448, those that do not hit the bug, and not on the 405 that do |
| SY7 | **HOLDS** | each fails somewhere: W1 15,537, W2 6,785, W3 3,186, W4 18,339 |

**W1 is the queue row's own guess,** "safe exactly where `from` has k NULs". It is wrong in both directions: with fewer NULs the room can run out first, and with a `size` larger than the buffer the k NULs do not help.

**One order matters.** The loop looks at `from[1]` before it looks at the room. With the room used up and a backslash in the last cell of `from` it reads behind; with any other byte there it returns NULL.

## The price of the theorem
What it would say: the claim above, over T's term, for any `from`, any `size`, any Lu ≥ 1 and k ≥ 1; row 552's value theorem is then an instance; and with row 1061, at `size` = Lu, "safe for the old loop" gives "safe for the fixed one" with the same text if and only if nothing hits the bug, as a theorem about two lists.

| part | builds | from what |
|---|---|---|
| `p2Out` on lists; done is k ≤ the NULs; it is `joinS` where the arguments are there | 1 | SudoP1Spec.lean's shape. `arg_clean` with no premise about the bug |
| the blocks as steps for any post; the two tests of the room (`room_ge`, `room_lt` are there); the doors: `from` twice, `user_args` twice | 2–3 | the texts of row 552 (GreenUnescD6V1, V2), as row 1061 took row 704's; `load_outLF`, `load_outRF` as they stand |
| two inductions, `faultise` | 1–2 | `safe3` and `fault3` with a third way to end, NULL |
| the claims, closed instances on either side, the reds | 1–2 | |
| **in all** | **5–8** | the stop: 10 |

**Recommendation: yes, at a low priority,** before the hardened and the compiled forms (rows 1064 and 1068 show that those are two builds each once this one is there).

## What it is not
- A census over four byte values and strings of at most 5 cells. It is a claim about every input only once it is a theorem.
- The packed form of the loop, not sudo. In sudo itself the caller computes `size` from the arguments, each one's length and one more, and that is enough, since no argument is written longer than it is. (Seen in every run; no theorem here says it: row 1071.) *(12-22: `p2_callers_size` says it, and the claim of this page is a theorem, `p2_safe_iff`, in three builds: `RESULTS-SUDO-P2-EXACT.md`.)*
- k = 0 is left out: there both loops write in front of `user_args`.
- T is tested, not proved. The C at -O0, one compiler.
- *Read by another head the same night (row 1070): it holds. On 40,000 cases of the reader's own, strings of up to 24 cells over all byte values, 18,065 of them with a `size` larger than the buffer (up to 2^64 - 1), 0 differ in the C, in T's term and in the claim. The order inside one step is told apart: if the room
  were looked at before `from[1]`, 546 of the 65,535 cases would come out otherwise.*
