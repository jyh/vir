# PREDICTIONS-CARES-CHECKED: the name writer of c-ares 1.11.0 compiled WITH bounds checks, in a buffer of any size (row 1082, step 3)

Written 2026-12-22 by the 329th vir head, on local branch `brownfield-p1dom`, after `S2B/CaresFault.lean` was green and before any build of the file below. The price is `PRICE-CHECKED-NEXT.md`, step 3: 1 to 2 builds; the row stops at 3.
The writer is that of c-ares 1.11.0, public and repaired since 2016 (CVE-2016-5180); nothing here goes beyond the function and its two buffers.

## The object
`Brownfield/S2B/X86EvChk.lean`, the twin of `X86Uc.lean` for this writer: any name that is a C string with labels shorter than 2^31 bytes, any store around the two buffers, the program that `lower3` gives.
1. `wvc_done`: the bytes that `enc` writes fit the buffer: the machine returns the length or -1, the buffer holds them, and the name and the store around are as they were.
2. `wvc_fault`: they do not fit: the machine comes back with the status FAULT, and every cell of the store around is as it was.

## Predictions
| id | prediction |
|---|---|
| CC1 | Green within 2 builds. Each printed name on propext, Classical.choice and Quot.sound at most. |
| CC2 | The premises are those of `cares_p1_x86_value_tight_reaches`, with `lower3` for `lower3u`. `wvc_fault` has two more: that the bytes do not fit, and that the name does not lie in the first \|out\| cells from the buffer's start. |
| CC3 | The room for the frames is that of the program without checks, 368 bytes and 56: the checks take no frame. |
| CC4 | **`wvc_fault` does not say that the name is as it was,** as `p1c_fault` says it of `from`. The shorter way of row 1082 looks at no block of the writer, and it knows only of cells outside of both buffers. That the name is untouched at a FAULT is a test (CB5 of `s4/PREDICTIONS-S4-CARES.md`). |
| CC5 | Reds, one error each: `wvc_fault` with the program without checks; `wvc_fault` where the bytes fit. |
| CC6 | No Lean file that is there now is edited and no heartbeat limit is raised. |

## What would show it wrong
A store around the buffers whose cells the fault does not leave alone: then `small_faults_closed` would be too weak for this, and the blocks would have to be gone through.
