# PRICE-CARES-NAME: the name is as it was when the checked c-ares writer ends in FAULT (row 1085)

Written 2026-12-22 by the 330th vir head, on local branch `brownfield-p1dom`. A price and a design; no Lean of it is written.

**What is missing.** `wvc_fault` and the second case of `wvc_ran` say that the cells around the two buffers are as they were, and nothing of the name. In the runs it was untouched on 20,244 of 20,244 (`logs/cares1087-ran-001.log`). The end state of a run cannot give it: a cell written and put back does not show. One has to know that the writer never stores through the name's pointer.

## What was found by reading
- **The pointers are not literals at the store sites.** The writer's term has 6 stores and 23 loads, and each takes its pointer from a variable that the `letE` in front of it has bound (`Brownfield/TL_cares_encode_mcv.lean`). So a reading like `afT` (SmallRoomAF.lean), which looks at names alone, does not see which pointer it is.
- **They stand in fixed places.** The function is one loop. Its argument is a tag and ten values; the buffer's pointer is the seventh of these eleven and the name's the eighth, and the variable in front of a store is a projection out of that argument: at all 6 stores the seventh, the buffer's; at 20 of the 23 loads the eighth, the name's, and at 3 the seventh (counted over the text of the term). *Row 1089:* followed through the binders by `tools/cares_pointer_places.py`: so it is at all 29, and each of the 55 calls calls the loop itself and hands the two places on as they are.
- **No capability comes from anywhere else.** A primitive works on numbers and Booleans; a load gives a number; a store gives back its own pointer; only `alloc` makes a new one, and the code has none (`wv_af`).
- **No second run is needed.** Row 1085 thought of the enlarged buffer again. But the claim is about every state of ONE run: each store goes through a region that is not the name's, and the regions do not meet. So nothing about the room, the labels or the NUL is asked, and the result holds for a run that returns as well as for one that faults.

## The design
1. `Brownfield/ReadOnly.lean`, which names no program.
   - Shapes of a value, for one capability c₀: `any`; `clean` (c₀ is nowhere in it); a pair of two shapes; `self` (the loop's own function).
   - `ck`: a Boolean reading of a code under a list of shapes, one for each variable. A store asks for a `clean` pointer. A call asks that the function is `self` and that the argument has the loop's shape, which is given and not searched. `alloc` and `free` are refused.
   - Soundness, along `stepIR`: the code, its environment and every frame keep their shapes, as `step_af` does it for `afS`. A store through a capability p ≠ c₀ changes a cell of p's region; with `WF` no such cell lies in c₀'s, and no step changes the regions. So c₀'s cells are as they were in every state that is reached.
   - Back to the source by `sim_n` and `match_start` (SmallRoom.lean).
2. `Brownfield/S2B/CaresName.lean`. The check is run on the OPEN code `lowerT eTyW` under the shapes [`any`, `clean`] for its two free variables, so the kernel compares no addresses. (On the closed term it would have to decide whether `name` and `q0` differ, and they are variables.) Then `wv_name_kept`: in every state that a run of the writer reaches, the name's cells are as they were; and `wvc_fault` once more with the name.
3. `wvc_ran` once more, the name's cells in both cases.
4. Reds: the check with the two shapes exchanged, so that the buffer is the one that may not be written (it has to give false); `clean` for both, which is no statement about c₀ (the use has to fail).

| step | builds |
|---|---|
| 1 | 2 to 3 |
| 2 and 3 | 1 |
| 4 | 1 |
| **all** | **4 to 5** |

Stop at 6, and after step 1's third build. Step 1 is the only one with a new idea. It serves every program of the first language that is one loop: sudo's `from` has its own proof already, through the blocks.

## What would make it wrong
- A result of a `letE` whose code ends in a branch: its two shapes have to be joined, and `any` in a pointer's place would make the check refuse a program that is right. At the six stores the `letE` has a bare projection in it and no branch.
- An operation of the `.m` family that returns a capability. Their results are numbers, Booleans and words by the table in Sig2.lean; the proof has to say so for each.

*Dated 2026-12-22, the 331st head: done (`RESULTS-CARES-NAME.md`): two builds, one audit and one run of reds. The design held, with two departures (*row 1091*): `clean` says only that the value itself is not c₀, and a pair that holds c₀ is `clean` too (what is taken out of it gets `any`); and the reds are not the second of step 4, `clean` for both, but `wv_name_kept` said of the buffer and a reading that asks nothing of a store. In step 2 the source's theorem came out for every store and not only for the caller's.*
