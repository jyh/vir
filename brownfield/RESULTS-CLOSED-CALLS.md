# RESULTS: every `_reaches` and every `_fast` theorem at a closed call (STATUS-vir row 993)

The predictions are `PREDICTIONS-CLOSED-CALLS.md`, pinned at a90e58ea before any Lean of this row was built. No file of an earlier row is edited, but for lines that point here.

**In one line:** the 41 theorems of row 991 that say "the compiled program reaches its answer", the 41 of row 995 that say it of the smaller program, and the two corollaries on musl's fix are each applied to closed arguments:
84 theorems with no premise left. So the premises of each can be met together, the room included.

## How
`closed_call NEW as NAME from TERM` (Brownfield/ClosedCall.lean) takes an old file's application of an old x86 theorem to closed arguments and builds the application of the new theorem from it.
| an argument of the new theorem | where it comes from |
|---|---|
| the C function's inputs, the store, the layout, the start state, and the facts about them | the old call, by the name of the premise |
| the context and the program | the new theorem's own two equations, which then hold by `rfl` |
| the size, the needs, the addresses and the stub of the program's code | the old call, if it is about the same program; evaluated by the kernel if not |
| the room, and `hOutL` in the two "tight" theorems | decided |

The kernel checks each result whole. `tools/mk_closed.py` writes the 27 files `S2B/Closed*.lean`; the text of each old call is copied as it stands. 35 of the 41 theorems have a call of their own in an old file that is used here.
Five have none under their own name (two theorems that compare versions of c-ares apply them at one), and take a sibling's: the same premises, by name, for another program or another bound. The sixth is hardened `crc32_z`: its own old file imports one whose build passes 53 GB, so it takes the call of the plain
`crc32_z` from row 991, and one premise more, that each byte is a byte, from c-ares's file.

## The predictions, scored
| id | prediction (short) | verdict | measured |
|---|---|---|---|
| CC1 | 84 theorems with no premise, the three standard axioms | **HOLDS** | 84, run bf-1122, EXIT=0; propext, Classical.choice, Quot.sound |
| CC2 | decided anew: the room, and `hOutL` in two; nothing else is missing | **FALSE** in its last part | `hbyte` for hardened `crc32_z`, because of the other source |
| CC3 | no old layout is too small; at least twice the ENV needed | **HOLDS** | every layout has at least 8,184 words of ENV, and no program needs more than 413: 19 times at least |
| CC4 | all files in under three minutes, no process over 12 GB | **HOLDS** in the run of record | 68 seconds, 10 GB (`logs/bf-1122.footprint.txt`). ⚠️ A run before it, bf-1115, had an import built again that passed 53 GB; see below |
| CC5 | the command in 120 lines, at most four repairs | **FALSE** in the repairs | 108 lines; six: two names of Lean's library; the program is called `pr` in one family and `p` is a pointer there; a shadowed variable; a missing type; and the two under "One thing to know" |

## The controls (bf-1123, three errors)
| id | the change | predicted | what happened |
|---|---|---|---|
| CX1 | 49 words of ENV for strlcpy, which needs 50 | the decision of `hEnv` | refused, with that inequality named; with 50 words the same call is made. Both leave the other facts about the layout open, so that only the room can fail |
| CX2 | the old program's context given to `strlcpy_x86_fast` by hand | at `hCdef` | refused there, with a recursion limit and not a mismatch |
| CX3 | the text's end at place 0, where the byte is 97 | `hLz` | `decide` proves it false; at place 1 it is true |

## One thing to know about Lean
**A declaration is checked by the kernel later, in another thread.** A command that calls `addDecl` and then reports success reports it too early: CX1 printed "CLOSED" for a theorem that the kernel then refused (bf-1119). The build
was red all the same, so no green run was wrong. The command waits for the kernel now. Then the kernel's work is charged to the elaborator's heartbeats, which stopped the two largest programs (bf-1120); it is kept out, as it is when the check is later.

## The run that passed 53 GB
bf-1115 was stopped by hand. Lake found the stored build of `X86WitCr.lean` out of date and built it again; row 991 had stopped the same evaluation at 47 GB. My census had asked whether the stored build exists, not
whether it is current, and `tools/footprint_guard.sh` follows one process that its needle names, and it named my own files. `tools/footprint_guard_all.py` watches every lean process of the tree until the build ends;
tried on three stand-ins, it stopped the large one inside the tree, and neither the small one nor the one outside.

## Limits
- One call for each theorem, on a text of one to four bytes, or for musl a message of eleven. It shows that the premises can be met together, not for which other inputs they can.
- The calls are about the model: a size of 15 bytes for every instruction, a code base at 0x400000. The byte runs of rows 986, 987, 994 and 995 have the real lengths and other addresses.
- What each theorem says of memory is unchanged: 12 of the 41 in each family, and the corollary.
- `closed_call` would accept an old call with `sorry` in it, and CX1 uses that. None of the 84 has one: their axioms are printed.

**A non-author read** (with rows 997 and 999, at 62071bcc): all 84 have no premise, by their types, and each is the named theorem applied to all its arguments. Corrected here: CC2, the size of the inputs, and the count of the theorems on memory.

**Build it again:** `python3 -I tools/mk_closed.py --check`, then `./logged-build.sh NAME` with the 27 modules `Brownfield.S2B.Closed*`: about a minute when what they import is built. `attempts/ClosedCallReds.lean` has the controls.

**Erratum (2026-12-20, STATUS-vir row 1019).** "In one line" says the 41 theorems of row 991 and the 41 of row 995 say "the
compiled program reaches its answer". What "answer" covers is said in RESULTS-TOTAL-OF.md and RESULTS-FIELD-READS-ALL.md, each
under **What "answer" covers**: the theorems named `…_out_reaches` and `…_out_fast` give the returned value and the cells
afterwards; the others give the returned value alone and say nothing of memory. A closed call changes none of it.
