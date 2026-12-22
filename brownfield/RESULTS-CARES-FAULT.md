# RESULTS-CARES-FAULT: a program that needs the room faults without it, and the c-ares 1.11.0 writer is safe if and only if its bytes fit (row 1082)

Scored 2026-12-22 by the 329th vir head, on local branch `brownfield-p1dom`, against PREDICTIONS-CARES-FAULT (03e9add8, written by the 328th head) and PREDICTIONS-CARES-CHECKED (f08c7f78). Four Lean runs: bf-1444, the first three files green at their first build; bf-1447, the fourth green at its first; bf-1446 and bf-1448, the reds. (bf-1442 waited 90 minutes for the lock and never started: it judged nothing.) Read on the same day by the 330th head, who wrote none of it (row 1088): the statements hold and no score changes. What that read put in is marked *row 1088*.
The writer is that of c-ares 1.11.0, public and repaired since 2016 (CVE-2016-5180); nothing here goes beyond the function and its two buffers.

**In one sentence** (`wv_safe_iff`): let `out` be the bytes that the specification `enc` writes for a name that is a C string with labels shorter than 2^31 bytes; if the name does not lie in the first |out| cells from the buffer's start, then, whatever else the store holds, no run of the writer faults if and only if `out` fits the buffer.
(*Row 1088:* the place of the name was missing from this sentence. It is a premise, `hap`; what it leaves out is under "What it is not". *Row 1094:* for the end in FAULT it is not needed, `wv_fault_any`, `RESULTS-CARES-BEHIND.md`.)
**And at the machine** (`wvc_done`, `wvc_fault`): the same writer compiled with the compiler's bounds checks returns the length or -1 with those bytes in the buffer where they fit, and ends in FAULT where they do not, for a name in the same place; every cell that the caller holds beside the two buffers is as it was.
(*Row 1088:* both ask for the premises of the compiler's theorem: the call laid out as `DriverCall` says, addresses from 0 to 2^60, cells that hold a 64-bit number, 368 and 56 bytes for the frames. When this was read, no closed call of either was proved. Now there are two, `wvc_closed_done` and `wvc_closed_fault` (`RESULTS-CARES-RAN.md`, row 1087). `wv_safe_iff` has its closed case, `dot_iff`.)

The bug of the CVE is in the size that the caller allots, one byte too few for a name like `\.`, and the writer is where it shows. `dot_iff`: for that name the writer is safe in three cells or more, and in no less; 1.11.0 allots two (`dot_faults`).

## How, without looking at a block of the writer
The writer has a theorem on its value in the tight room, whatever the buffer held before. Enlarge the buffer to |out| cells and put behind the real ones a value that the writer will change. That run returns, and has changed it. The run in the real buffer goes step by step with it until it is refused an access: if it never were, no store would have touched that cell.
The lemma, `small_faults_closed`, names no program. It asks that the compiler's fragment takes the program and that the code names no `alloc` and no `free`, two Booleans which the kernel evaluates, and that the run in the enlarged buffer returns and has changed a cell behind the real one. So it can serve any program that is known to return in a tight room, with its value, whatever the buffer held before. For sudo's loop the same half took a file of 507 lines that goes through the blocks.

**Two stores were enough.** The design had three: the two buffers alone, the same with the buffer enlarged, and the caller's store. But the cells need to agree only on the small store's part of each region that the large one has. So the caller's store, with whatever else it holds, is compared with the enlarged pair at once.

## The theorems
| file | names | what they say |
|---|---|---|
| `Brownfield/SmallRoom.lean` | `op_under`, `step_under`, `run_under`, `small_stuck`; `faults_of_stuck` | names no program: one step, a run, the refusal, in the compiler's first language; a run there that is stuck is a fault of the source |
| | `noAF_run`, `small_faults` | the lemma for a typed term, with the premises of its compilation at the large store |
| `Brownfield/SmallRoomAF.lean` | `afT`, `run_af`, `small_faults_closed` | the same without a type: that the code names no `alloc` and no `free` is a Boolean. This is the one that is used |
| `Brownfield/S2B/CaresFault.lean` | `two_rooms`; `wv_fault_small`, `wv_safe_iff`; `dot_iff`, `dot_faults` | the enlarged buffer; the sentence above, and its faulting half with the store around; the name `\.`, no premise left |
| `Brownfield/S2B/X86EvChk.lean` | `wvc_done`, `wvc_fault` | the two ends at the machine |

## Scores of PREDICTIONS-CARES-FAULT
| id | verdict | measured |
|---|---|---|
| CF1 | **HOLDS** | both objects at the first build, bf-1444; the printed names on propext, Classical.choice and Quot.sound at most |
| CF2 | **FALSE as worded** | no block is looked at, that half holds. The list is wrong both ways: the typing and `wv_srcInRange_typed` are not used by object 2, and `wv_noFaultPVT`, the safe half in the tight room, is used and was not on it |
| CF3 | **FALSE as worded, to the good** | of the three premises on addresses one is left: the name does not lie in the first \|out\| cells from the buffer's start. That the buffer starts at 0 or later, and ends below 2^60, came from the typing, which is not used. Nothing is asked of what the buffer holds, as predicted, and nothing of the name's cells either |
| CF4 | **HOLDS** | no case of its own. (The pin's reason covers a name that is refused before anything is written. A name refused later, like `a..`, has bytes in `out`, and there they count as for any other) |
| CF5 | **HOLDS** | which access is refused is not said |
| CF6 | **HOLDS** | bf-1446 `saltbuild EXIT=1`, three errors, at 18, 47 and 67 as pinned, each where the changed premise is used |
| CF7 | **HOLDS** | new files only; no heartbeat limit raised |

## Scores of PREDICTIONS-CARES-CHECKED
| id | verdict | measured |
|---|---|---|
| CC1 | **HOLDS** | green at the first build, bf-1447; the same three axioms |
| CC2 | **HOLDS** | the premises of `cares_p1_x86_value_tight_reaches`, `lower3` for `lower3u`; the two more in `wvc_fault` |
| CC3 | **HOLDS** | 368 bytes and 56 |
| CC4 | **HOLDS** | `wvc_fault` is silent on the name |
| CC5 | **HOLDS, one of the two is weak** | bf-1448 `saltbuild EXIT=1`, two errors, at 40 and 84 as pinned. The one at 40, the program without checks in the place of the one with them, was stopped by the recursion limit: a refusal, and no proof that the two differ. They do: 71,596 instructions and 71,712 (`s4/logs/s4cw-001.log`) |
| CC6 | **HOLDS** | one new file; no limit raised |

## What it is not
- **Where the fault is, is not said,** nor that it is a write. (*Row 1095:* the refused access is not below the buffer's end, `refused_at`, `RESULTS-CARES-BUFFER.md`.) The run of the bytes says so (`s4/RESULTS-S4-CARES.md`, CB5): a test.
- **`wvc_fault` does not say that the name is as it was,** nor what the buffer holds. The lemma knows of the cells outside of both buffers only. For the name one has to know that the writer never stores through that pointer; that is proved since, and `wvc_fault_name` has it (`RESULTS-CARES-NAME.md`, row 1085). The buffer is full with the first bytes, which is proved too: `wvc_fault_full` (`RESULTS-CARES-BUFFER.md`, row 1095).
- **A call whose name lies less than |out| cells behind the start of a buffer that is too short is outside of the theorem:** the enlarged buffer has no place there. In the room that 1.11.0 computes this is one place only: on the 5,471 names of `s4/` that room is short by one cell on 191 and by none on the others (`tools/cares_room_short.py`), so a name is left out only if it begins in the very cell behind the buffer. That is a count and no proof (*row 1088*). It is also the one place where the unchecked writer changes the name; the checked one does not, by a test (*row 1091*: `RESULTS-CARES-NAME.md`, NM9 and NM10). *Both are theorems by now: of the checked writer `wvc_ran_behind` (row 1102, `RESULTS-CARES-BEHIND.md`), of the unchecked one on one call `wvu_closed_behind` (row 1104, `RESULTS-CARES-HARM.md`).*
- The two ends are in the layout's terms (a store, `DriverCall`), not in raw cells at the addresses where `s4/` ran the code. `wvc_ran` has them in raw cells (`RESULTS-CARES-RAN.md`, row 1087).
- The machine is x86lean's model; a cell of 64 bits holds one byte. It is one function of c-ares, cut out as `object-CARES/` says.
- FAULT ends the call with a status. The repair of 1.12.0 is the size, and that is another theorem of this folder.

## The price
`PRICE-CHECKED-NEXT.md` had 5 to 8 builds for steps 1 to 4. It took 2 and the 2 runs of the reds.
