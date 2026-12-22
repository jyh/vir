# PRICE-CHECKED-NEXT: which other vulnerable program could get the two ends of row 1077, and what it lacks (row 1081)

Written 2026-12-22 by the 327th vir head, on local branch `brownfield-p1dom`. No Lean was run. A price, not a result. It leans on `S2B/CheckedEnd.lean`, which was written and not yet built when this page was written *(green the same day, bf-1436)*.

Row 1077 is about one program, sudo's old loop compiled with bounds checks: on every input it returns, or it ends in FAULT with everything around the buffer as it was. The file under it names no program. What a second program needs of its own is a theorem that the compiled term FAULTS on the inputs where it does not return.

## Was such a run ever stated for another compiled term?
No. Four old programs with a known bug have a term here (sudo's loop in other shapes too, which are left out: it is the same bug):

| program | the bug | said of the runs that fault | compiled |
|---|---|---|---|
| sudo 1.9.5p1, the loop | CVE-2021-3156 | every input (`p1u_safe_iff`, `p1u_fault_run`) | yes; row 1077 |
| **c-ares 1.11.0, the writer** | CVE-2016-5180 | one name, `\.` (`p1_refuted`), over an earlier term that is not the one compiled | **yes**, plain and hardened, with the value in the tightest room (`cares_p1_x86_value_tight_reaches`) and the room for its frames |
| cJSON_Minify 1.7.10 | CVE-2019-11834, 11835 | every text, and the place (`cj_safe_iff`, `cj_fault_is_behind`) | no; 13 to 28 builds (PRICE-CJSON, Addendum 5) |
| musl's old `__dn_expand` | an overflow, and a loop without end | single messages (`RefuteDnExpand.lean`, `v1_diverges_D3`) | no; the two compiled versions are the repaired ones |

**The nearest is the c-ares writer.** All that it lacks is on the source's side. musl's old function is the furthest: it has three ends and not two, since some messages make it run for ever.

## What would be said of it
For any name that is a C string with labels shorter than 2^31 bytes, and a buffer of any size, let `out` be the bytes that the specification `enc` writes for that name. Compiled with checks, the machine
1. returns the length, or -1, with `out` in the buffer, where `out` fits; or
2. ends in FAULT where it does not, with the name and every other cell that the caller holds as they were.

The bug of the CVE is in the size that the caller allots, one byte too few, and the writer is where it shows. So case 2 is the CVE stopped.

## Is that the true domain?
Asked before pricing, on a model of the C (`tools/cares_fault_room.py`, 0.2 seconds, over the names of `tools/cares_native.py`). The earlier check had asked one room below the tight one; this asks every room.

| asked | result |
|---|---|
| 5,471 names, each in every room from 0 to \|out\| + 1: 35,291 cases | it faults if and only if the room is below \|out\|, and always at the write to the first cell behind the room; 0 cases against |
| the same names in the room that 1.11.0 computes | 191 fault, and those are the 191 whose `out` is longer than that room |
| the same names with no NUL in the region | 3,517 read behind the name, 1,954 return -1 before they get there: such names are outside of the claim |

## A shorter way to the missing half
For sudo's loop the runs that fault were proved by going through its blocks again (a file of 507 lines for the compiled term). The c-ares writer has a theorem from which it should follow without that: its value in the tight room, **for any bytes that the buffer held before**.

- Take the buffer enlarged to |out| cells, and let the last one hold something else than the last byte of `out`. The run there returns, and that cell has changed.
- Run the same code in the small buffer. A load or a store asks a region only whether the index is inside. So the two runs go step by step together until the small one is refused an access.
- If it were never refused, it would return too, and the extra cells would be as they were. One of them has changed.

So the small run is refused, and what refuses it is an access behind the buffer. No block of the program is looked at. The same lemma would serve any program that has a value theorem in a tight room, does not allocate or free, and writes its last byte.

Three things that it needs, seen by reading and not proved:
- **No `alloc` and no `free`.** `alloc` takes the address behind the last region, so it sees a region's size. The writer has neither. It is easiest to say in the compiler's first language, where code is a table and is not substituted into; `fault_transfer` already goes that way and back.
- **Free addresses behind the buffer.** The enlarged buffer must not run into the name. That is a premise on where the two lie, or a second lemma that moves a region. At fixed addresses far from each other, as in `s4/`, it is a bound on the length.
- **The frame.** The two buffers alone first, and then in a larger store: a refused access behind a region that is there stays refused.

## The price
| step | builds |
|---|---|
| 1. the lemma, no program named | 2 to 4 |
| 2. the writer faults if and only if `out` does not fit, for the typed term too | 1 |
| 3. the two ends at the machine, any store around the two buffers (`X86Uc.lean`'s twin) | 1 to 2 |
| 4. the reds | 1 |
| **the theorem in the layout's terms** | **5 to 8** |
| 5. raw cells at fixed addresses, a closed call on `\.` in the room that 1.11.0 computes | 2 to 3 |

**7 to 11 builds with raw cells.** Step 1 is the only one with a new idea, and it decides: if it is not green at its second build, stop, and price the blocks instead (sudo's took 4 builds for its first term and 2 for each of the next two, reds included).

What sudo's row had and this one would not: the bytes of the c-ares writer were never run natively (`s4/` ran CRC-32 and sudo), so there is no run to hold the theorem against. That is a row of its own.

*Dated 2026-12-22, the 329th head: steps 1 to 4 are done (`RESULTS-CARES-FAULT.md`): two builds, both green at the first, and the reds in two more runs. The first two of the three things that the lemma needs came out smaller: `alloc` and `free` are read off the code, and of the addresses only the name's place is asked. The bytes were run too (`s4/RESULTS-S4-CARES.md`, row 1083). Step 5 is open.*
*Dated 2026-12-22, the 330th head: step 5 is done too (`RESULTS-CARES-RAN.md`, row 1087), one build and one run of reds.*

## What would make it wrong
- A second look at a region's size that I have not seen: a step of the first language that reads the map of regions other than by `load`, `store`, `alloc` and `free`. I read `opStep` and found none.
- A name on which the writer returns -1 before it writes: then `out` is empty, it fits in every buffer, and there is nothing to prove. The lemma must not ask for a last byte there.
- The census is of a model, compared with the C by `tools/cares_xm_native.py`, and its names are short: all of up to 6 bytes over four byte values, and the boundary names of that file.
