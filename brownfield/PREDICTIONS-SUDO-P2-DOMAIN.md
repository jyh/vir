# PREDICTIONS-SUDO-P2-DOMAIN: where the FIXED loop of sudo 1.9.5p2 is safe, exactly (row 1066)

Written 2026-12-21 by the 321st vir head, on local branch `brownfield-p1dom`, before the tool is run. No Lean here: a census, and a price for the theorem. Row 552's theorem (`unesc_packed_value`) has the fixed loop's value wherever `from` holds its k arguments and `size` is at most the cells of
`user_args`: the right text, or NULL where that does not fit. What it does on any other input is said nowhere.

## The claim
`p2Out l k` is one pass over the cells of `from` with k arguments to read: (the bytes that the loop would write with room without end, whether it comes to the end of the k arguments). It differs from row 1059's `p1Out` in one thing: a backslash before a NUL is KEPT, so no NUL is ever passed over.

| cells left | written | then |
|---|---|---|
| any, k = 0 | nothing | **done** |
| none, or one backslash alone, k ≥ 1 | nothing | **not done**: the next read is of the cell behind `from` |
| NUL, r | a space | r with k - 1 |
| backslash, c, r with c no NUL and no space | c | r with k |
| b, r, any other | b | r with k |

Let N be the number of bytes written, Lu the cells of `user_args`, k ≥ 1. **The run is safe if and only if**
- it is done and N ≤ Lu; or
- `size` < N and `size` ≤ Lu: the room runs out, and it returns NULL, before it has read behind `from` or written behind `user_args`.

Then it returns `user_args` with the text, its last byte made a NUL, if it is done and N ≤ `size`; else NULL, with the first `size` bytes of the text in `user_args`. **"Done" is the same as "`from` holds at least k NULs".**

So with the caller's `size` ≤ Lu: safe if and only if `from` holds its k arguments, or the room runs out before `from` does. The queue row's guess, "safe exactly where `from` has k NULs", is W1 below.

## The run
`tools/sudo_p2_domain.py`: every string of cells over {NUL, `a`, backslash, space} of length 0 to 5, every k from 1 to its NULs + 1, every Lu from 0 to its length + 2, `size` = Lu, Lu + 1 and (where Lu ≥ 1) Lu - 1. Against the spec: a loop written from the C, statement by statement; the native C at -O0 between two
guard pages; T's plain `--movechk` term (Lu = 0 left out: no store has an empty region).

## Predictions
| id | prediction |
|---|---|
| SY1 | 0 cases differ between the spec and the loop written from the C: the answer, the cells, and which buffer is overrun first and where. |
| SY2 | 0 differ in the native C. |
| SY3 | 0 differ in T's term, and each of its faults is a refused load of the FIRST cell behind one of the two buffers. |
| SY4 | "Done" and "at least k NULs" agree on every case. |
| SY5 (it can fail) | With `size` = Lu and the k arguments there, no case faults; with `size` = Lu and fewer than k NULs some cases are safe, and each of them returns NULL. |
| SY6 | With `size` = Lu every input on which the OLD loop is safe is one on which the fixed one is. On those both return the same if and only if no argument hits the bug. |
| SY7 | Each wrong spec fails somewhere: W1 (safe if and only if at least k NULs are there), W2 (a backslash before a NUL passes over it, as in the old loop), W3 (N < `size` for a text that fits), W4 (`size` never looked at). |

## What would show it wrong
The order inside one step. The fixed loop looks at `from[1]` BEFORE it looks at the room. So with the room used up and a backslash in the last cell of `from` it reads behind, where with any other byte there it returns NULL. The claim says that by its second row; if the C did it the other way round, SY2 would show it.
