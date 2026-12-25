# PRICE-CARES-ONE-IMAGE: the two passes of c-ares 1.11.0 as runs of ONE program that holds both codes, priced before any Lean (row 1141)

Written 2026-12-22 by the 355th vir head. **A reading and a price: no Lean was written or run for this page.** Every statement below about a theorem that does not exist yet is a plan, and the first build can refute it. The two passes are those of `ares_create_query` in c-ares 1.11.0 (CVE-2016-5180, public and repaired since 2016).

## What way A has, and what it leaves

Way A is whole (rows 1133, 1135, 1138, 1139): `two_pass_frame` (TwoPassFrame.lean) says, on its premises, that the compiled count runs and returns, that after the caller's moves (`glueC`, a function in Lean) the compiled name writer runs in a buffer of the size that the count gave, and what the cells from the buffer's address hold before and after. Each run there is a run of ITS OWN `X86.Program`: the count's (`PKr`), the writer's without checks (`PRu`), the writer's with checks (`PR`). `codes_apart` (TwoPassCode.lean) says that no address has an instruction of the count and of a writer, and row 1140 that each of the three has an instruction at its base. No theorem says that one program holds two of the codes and that both runs are runs of it.

## The reading

1. **What a run needs of its program.** `X86.stepP p s` (x86lean, Program.lean) fetches `p.at? s.rip` and nothing else of `p`; with no instruction there it halts the model, and a halted model does not move. So a run of n steps that has NOT stopped fetched an instruction at each of its steps.
2. **The lemma exists.** `Brownfield.NS.runP_sub` (StepsMop.lean): if every instruction of `p'` is an instruction of `p` at the same address, and the run of `p'` for n steps from s has not stopped, then the run of `p` for n steps from s IS that run (an equation of two machines). Nothing is asked of where `rip` stays: "not stopped" carries it. Row 1141's question "are the runs known to stay in the part's range" needs no answer.
3. **The runs of way A have not stopped.** `two_pass_frame` gives `stopped = false` for the count's run at n1, for the run of the writer without checks at n2, and for the run of the writer with checks at its n2 (a FAULT is a normal return to the driver with a status, not a halt of the model).
4. **A program of two codes.** x86lean has no union of two programs. The tree has the shape and its two lemmas: WrapWit.lean (rows 1000 and 1001) builds `{ code := low.code ++ more }`; `at?_app_left` (an instruction of the first list is one of the whole) and `at?_app_right` (where no pair of the first list has the address, the whole answers as the second list). For the second, "no pair of the count's code has an address at which a writer has an instruction" is `asm_at_ge` on the count's list (CaresOwnOnly.lean) against the writer's `_range` theorem: the arithmetic of `codes_apart`.
5. **Two images, not one.** The two writers stand at the SAME base (they are two compilations of one program), so no one program holds both. Way B is two programs: the count with the writer without checks, and the count with the writer with checks. One image with all three would need a writer compiled at a third base: a new program, with its size bound and its run theorem built again (not priced here).

## The plan (what a row would build)

One module, `Brownfield/S2B/TwoPassImage.lean`, importing TwoPassFrame.lean and TwoPassCodeAt.lean:
- `runP_stuck`, `runP_sub` and `halt_stop` from StepsMop.lean, and `map_or_some`, `find?_app_none`, `at?_app_left`, `at?_app_right` from WrapWit.lean, COPIED BY SCRIPT (about 45 lines): neither file is in TwoPassFrame.lean's import closure (316 modules, read by a script over the import lines), and an import of WrapWit.lean would bring the CRC-32 witness's large bounds into the build.
- `imgU ilen := { code := (PKr ilen).code ++ (PRu ilen).code }` and `imgC ilen` with `PR`.
- Four containments (the count in each image by `at?_app_left`; each writer in its image by `at?_app_right` and the range arithmetic).
- `two_pass_image`: `two_pass_frame`'s premises unchanged; its conclusion with `imgU ilen` in the place of `PKr ilen` and `PRu ilen` in the first writer's clauses, and `imgC ilen` in the place of `PKr ilen` and `PR ilen` in the second writer's. The machine between the passes is `glueC` of the count's run OF THE IMAGE. Proof: `two_pass_frame`, then one rewrite by `runP_sub` per run (three runs, each named many times in the statement).
- `imgU_at`, `imgC_at`: each image has `stub0` at 0x200080000000 AND at 0x200000000000 (row 1140's closed lines through the containments), so the image is known to hold both codes' first instructions.
- One closed call on `cpu2`, and a red (an image whose second list is placed so that the containment of the writer fails: the count's code with the count's code again).

**Price: 2 to 4 Lean runs, a stop at 5.** The less sure parts: the rewrite of a run that occurs under `glueC` and under binders (`∀ i < …`), which may need `simp only` in place of `rw`; the count's run appears in BOTH writers' clauses, once to be read as a run of `imgU` and once of `imgC`, so the statement has to be written with both and the rewrites aimed; `at?_app_right`'s side condition on the pairs of a compiled list (membership in `S3.asm`, as `PKr_range`'s proof has it).

**The first build that could refute it:** the module's own. What would: `runP_sub` not applying because a run of way A is stated at a number of steps for which "not stopped" is not given (read: it is given for all three); an image whose `at?` Lean has to search to prove a containment (the two lemmas of WrapWit.lean avoid the search; the build time shows it).

## What way B would NOT give

- **The caller's moves stay a function in Lean.** Between the two runs the image's machine is changed by `glueC`: no instruction of the image performs the seven writes, the four registers and the jump. One program in which the caller's code RUNS is the wrapper of rows 1000 and 1001 (hand-written instructions with their own proof, for CRC-32): that is a campaign of its own and is not priced on this page.
- **Not the library's image.** The addresses are s4/'s and this layer's own choices (the count 2 GiB above the writer); c-ares links its functions elsewhere, and its caller allocates the buffer between the passes.
- **Not the bytes.** The model keeps code outside memory: an image here is a list of (address, instruction) pairs, not memory cells that hold an encoding.
- **Nothing new about the runs.** Every fact of `two_pass_image` is a fact of `two_pass_frame` read on another program; the image adds that the two codes can be held together, and nothing on what either does.

## Is it worth a row?

It closes the sentence "each run is of its own `Program`" on RESULTS-CARES-TWO-PASS for the pair of codes, at a small price, and it changes no claim about the bug. It does not move the larger gap (the caller's moves are not instructions). My reading: a P3 row, after rows 1140 and 1142, and before any work on a compiled caller.
